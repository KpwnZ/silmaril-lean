package main

import (
	"fmt"
	"strings"

	"go.starlark.net/starlark"
	"go.starlark.net/syntax"
)

// These controls use Go mutation syntax outside the checked UTF-8 grammar.
// Program.Init leaves partial globals mutable, so a host write after the
// failing loop can observe release of the same iterator guard.
func checkGoLoopControls() (int, error) {
	cases := []struct {
		name, setup, edit, errorText string
	}{
		{"list", "[1, 2]", "alias.append(3)", "cannot append to list during iteration"},
		{"dict", "{'first': 1, 'second': 2}", "alias['late'] = 3", "cannot insert into hash table during iteration"},
	}
	for _, control := range cases {
		source := fmt.Sprintf(`items = %s
alias = items
def walk():
    for item in items:
        %s
out = walk()
`, control.setup, control.edit)
		_, program, err := starlark.SourceProgramOptions(&syntax.FileOptions{}, control.name+"-guard.star", source,
			func(string) bool { return false })
		if err != nil {
			return 0, err
		}
		thread := new(starlark.Thread)
		globals, err := program.Init(thread, nil)
		if err == nil || !strings.Contains(err.Error(), control.errorText) || globals["out"] != nil ||
			globals["items"] != globals["alias"] || thread.CallStackDepth() != 0 {
			return 0, fmt.Errorf("%s iterator guard: got %v with globals %v", control.name, err, globals)
		}
		switch items := globals["items"].(type) {
		case *starlark.List:
			if items.Len() != 2 || items.Append(starlark.MakeInt(3)) != nil {
				return 0, fmt.Errorf("list guard left the wrong state after failure: %v", items)
			}
		case *starlark.Dict:
			if items.Len() != 2 || items.SetKey(starlark.String("late"), starlark.MakeInt(3)) != nil {
				return 0, fmt.Errorf("dict guard left the wrong state after failure: %v", items)
			}
		default:
			return 0, fmt.Errorf("unknown residual iterable %v", items)
		}
	}
	return len(cases), nil
}
