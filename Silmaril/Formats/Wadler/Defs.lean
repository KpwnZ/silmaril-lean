module

/-!
# A Wadler-style document algebra and a deterministic renderer

A small, self-contained document (`Doc`) algebra in the style of Philip Wadler,
*A prettier printer* (in *The Fun of Programming*, Palgrave 2003; author's copy
<https://homepages.inf.ed.ac.uk/wadler/papers/prettier/prettier.pdf>), together
with a **total, deterministic, width-parameterized renderer** `pretty : Nat → Doc → String`.

This is the concrete *algebra and renderer* only. A generic, relational
pretty-printer specification (the set of admissible layouts of a document, as a
relation) is developed in a separate lane; this module neither restates nor
depends on it.

## The document algebra

`Doc` is Wadler's user-facing constructor set:

* `nil` — the empty document (unit of concatenation);
* `text s` — a literal string, assumed newline-free (see caveats);
* `line` — a potential line break; flattened to a single space, otherwise a
  newline followed by the current indentation;
* `cat x y` — concatenation (written in the paper as `x <> y`);
* `nest i x` — increase the indentation of `x` by `i` columns; the indentation
  is the number of spaces emitted after each `line` that breaks;
* `group x` — the layout *choice*: render `x` flat on the current line if the
  flattened form fits the width, otherwise render `x` with its breaks.

## Semantics (what the renderer does)

`render w i k d = (out, k')` lays out `d` at **width** `w`, under current
**indentation** `i`, starting from **column** `k`, returning the emitted string
`out` and the column `k'` after it.

* **Measurement.** `flat d` is the one-line (fully flattened) rendering of `d`,
  and `flatW d` is its width. `flatW_eq_length` proves `(flat d).length = flatW d`,
  so `flatW` is an exact character count (`text` assumed newline-free).
* **Newline / nesting.** A `line` that breaks emits `"\n"` then `spaces i`
  (`i` spaces), and resets the column to `i`. `nest j` adds `j` to `i` for the
  enclosed document; it has no effect on `text` or on a `line` rendered flat.
* **Choice (the one deviation worth stating up front).** `group x` is laid out
  flat exactly when `k + flatW x ≤ w`, i.e. when the group's *own* flattened
  width fits in the remaining columns from the current position; otherwise `x`
  is rendered with its breaks (inner groups re-decide). This is a **local**
  fits-test.

`pretty w d := (render w 0 0 d).1` renders from column 0 under no indentation.

## Deviations from the paper and caveats

1. **Local fits-test (not continuation-scanning).** Wadler's `best`/`fits` use a
   work list so that the fits-test for a group also sees the text that *follows*
   the group on the current line (up to the next forced break). Here each `group`
   is decided solely from its own flat width against the remaining columns. The
   benefit is that `render` is a plain structural recursion on `Doc`: it is total
   without a termination argument, it reduces in the kernel (so the examples and
   boundary laws hold by `rfl`), and the equational theory below is elementary.
   The cost is that this is **not** Wadler's optimal layout: a group may be kept
   flat even though trailing text then overflows `w`, and trailing text never
   forces an otherwise-fitting group to break. A faithful continuation-scanning
   renderer (and an optimality statement) is left to a follow-up.
2. **`group`, not a general union.** We expose `group` (flatten-or-break) rather
   than Wadler's general document union `x :<|> y` with its side condition. This
   is the usual user-facing subset.
3. **`flatten` fused into measurement.** Instead of a normal-forming
   `flatten : Doc → Doc`, we give `flat : Doc → String` (the flat rendering) and
   `flatW : Doc → Nat` (its width), which is all the renderer consults.
4. **`text` is assumed newline-free.** The renderer does not scan `text` for
   embedded `'\n'`; `flat`/`flatW`/column accounting assume clean text. Passing a
   `text` containing a newline is outside the contract.
5. **Observational equivalence.** `Doc.Equiv x y` means `x` and `y` render
   identically at *every* width, indentation and column. The monoid, `nest` and
   `text`-homomorphism laws of the paper hold under it (see `Thms`); the
   general `group`-distribution laws do **not**, by deviation (1), and are not
   claimed.

New definitions (no source code reused; the paper is the conceptual reference).
-/

@[expose] public section

namespace Silmaril.Formats.Wadler

/-- A Wadler-style document: `nil`, literal `text` (assumed newline-free), a
breakable `line`, concatenation `cat`, indentation `nest` and the layout choice
`group`. -/
inductive Doc where
  | nil
  | text (s : String)
  | line
  | cat (x y : Doc)
  | nest (i : Nat) (x : Doc)
  | group (x : Doc)
  deriving DecidableEq, Inhabited

namespace Doc

/-- The flat (one-line) rendering of a document: every `line` becomes a single
space and `nest`/`group` are transparent. -/
def flat : Doc → String
  | .nil => ""
  | .text s => s
  | .line => " "
  | .cat x y => flat x ++ flat y
  | .nest _ x => flat x
  | .group x => flat x

/-- The width of the flat rendering, i.e. `(flat d).length` (`flatW_eq_length`). -/
def flatW : Doc → Nat
  | .nil => 0
  | .text s => s.length
  | .line => 1
  | .cat x y => flatW x + flatW y
  | .nest _ x => flatW x
  | .group x => flatW x

/-- `spaces n` is the string of `n` spaces, emitted after a breaking `line`. -/
def spaces : Nat → String
  | 0 => ""
  | n + 1 => " " ++ spaces n

/-- The renderer. `render w i k d = (out, k')` lays `d` out at width `w`, current
indentation `i`, starting column `k`; `out` is the emitted text and `k'` the
column after it. A breaking `line` emits a newline and `i` spaces; a `group` is
flattened exactly when its flat width fits the remaining columns
(`k + flatW x ≤ w`). Structural recursion on `d`. -/
def render (w : Nat) : (i k : Nat) → Doc → String × Nat
  | _, k, .nil => ("", k)
  | _, k, .text s => (s, k + s.length)
  | i, _, .line => ("\n" ++ spaces i, i)
  | i, k, .cat x y =>
      let rx := render w i k x
      let ry := render w i rx.2 y
      (rx.1 ++ ry.1, ry.2)
  | i, k, .nest j x => render w (i + j) k x
  | i, k, .group x =>
      if k + flatW x ≤ w then (flat x, k + flatW x) else render w i k x

/-- Render a document to a string at the given width, from column 0 under no
indentation. The public deterministic `Doc → String` renderer. -/
def pretty (w : Nat) (d : Doc) : String := (render w 0 0 d).1

/-- **Observational equivalence**: two documents that render identically at every
width, indentation and starting column. An equivalence relation (`Thms`), under
which the monoid, `nest` and `text` laws hold. -/
def Equiv (x y : Doc) : Prop := ∀ w i k, render w i k x = render w i k y

end Doc

end Silmaril.Formats.Wadler
