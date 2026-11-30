module

public import Silmaril.Computability.BusyBeaver.Composition.Compiler.Defs
public import Silmaril.Computability.BusyBeaver.Notation

@[expose] public section

namespace Silmaril.Computability.BusyBeaver

/-- Parse two compact machine literals and compile the gate to a single-tape program.
Parse errors are returned in operand order. The output uses indexed states and symbols. -/
def Program.composeParsed (g : Gate) (left right : String) : Except NotationError Program := do
  let p ← Program.parse left
  let q ← Program.parse right
  return p.compose g q

end Silmaril.Computability.BusyBeaver
