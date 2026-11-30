module

public import Silmaril.Languages.Rust.Grammar.LocalLet.Initializer.Defs

/-!
# Initialized let bodies

A body in this fragment is an ordered sequence of scoped initialized local
lets, ending at the closing brace with an empty tail. Each declaration uses
the independent pattern, type annotation, and initializer relations. The
sequence threads the exact sibling suffix from one declaration to the next.
-/

@[expose] public section

namespace Silmaril.Languages.Rust.Grammar

/-- A declaration and the syntactic measures used to budget its parsing.
An omitted annotation can use a type depth bound of zero. -/
structure LetBodyEntry where
  pattern : Pattern
  statement : Stmt
  typeDepthBound : Nat
  initializerDepth : Nat

/-- One scoped statement up to and including its written semicolon. -/
abbrev LetBodyDeclaration (eofByte : Nat) (trees : List TokenTree) (entry : LetBodyEntry)
    (rest : List TokenTree) : Prop :=
  InitializedLetPrefix
    (ScopedLetType eofByte (· ≤ entry.typeDepthBound))
    (fun _ input expr rest => LetInitializerPrefix input expr rest entry.initializerDepth)
    eofByte trees entry.pattern entry.statement rest

/-- The complete children of a brace group, with one derivation per
statement and no tail. The next declaration starts at its predecessor's
untouched suffix. -/
inductive InitializedLetBody (eofByte : Nat) : List TokenTree → List LetBodyEntry → Prop where
  | empty : InitializedLetBody eofByte [] []
  | cons {trees rest : List TokenTree} {entry : LetBodyEntry} {entries : List LetBodyEntry} :
      LetBodyDeclaration eofByte trees entry rest →
      InitializedLetBody eofByte rest entries →
      InitializedLetBody eofByte trees (entry :: entries)

/-- The statement calls the pattern, type, and expression productions at
the same fuel. The expression bound includes the overhead from #6520. -/
def LetBodyEntry.requiredFuel (entry : LetBodyEntry) : Nat :=
  max (patternWeight entry.pattern) (max entry.typeDepthBound (entry.initializerDepth + 2))

/-- Sufficient fuel for the ordered body alone, including one unit to
observe grouped EOF. A later statement needs its budget after each earlier
statement has consumed one unit from the body budget. -/
def initializedLetBodyFuel : List LetBodyEntry → Nat
  | [] => 1
  | entry :: entries => (max entry.requiredFuel (initializedLetBodyFuel entries)) + 1

end Silmaril.Languages.Rust.Grammar
