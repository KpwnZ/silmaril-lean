module

public import Silmaril.Prelude.Span.Defs

/-! # File-tagged half-open spans

A `FileSpan FileId` pairs a `Span.Absolute` with a file identifier,
enabling operations over multi-file source ranges. The identifier type is
abstract; callers may use paths, content hashes, integers or any other key. -/

@[expose] public section

namespace Silmaril.Formats.FileSpan

/-- A half-open byte range together with its source-file identifier. -/
structure FileSpan (FileId : Type*) where
  file : FileId
  span : Span.Absolute
  deriving Repr

instance [DecidableEq FileId] : DecidableEq (FileSpan FileId) := by
  intro a b
  cases a; cases b
  simp only [FileSpan.mk.injEq]
  exact And.decidable

variable {FileId : Type*}

namespace FileSpan

/-- Both file spans live in the same source file. -/
def SameFile (a b : FileSpan FileId) : Prop := a.file = b.file

instance [DecidableEq FileId] (a b : FileSpan FileId) : Decidable (SameFile a b) :=
  inferInstanceAs (Decidable (a.file = b.file))

/-- The span fits in a source of `limit` bytes (an empty span at `limit` fits). -/
def Fits (s : FileSpan FileId) (limit : Nat) : Prop := s.span.Fits limit

instance (s : FileSpan FileId) (limit : Nat) : Decidable (s.Fits limit) :=
  inferInstanceAs (Decidable (s.span.Fits limit))

/-- Child is in the same file and its span is contained in the parent's span. -/
def Within (child parent : FileSpan FileId) : Prop :=
  SameFile child parent ∧ child.span.Within parent.span

instance [DecidableEq FileId] (child parent : FileSpan FileId) : Decidable (child.Within parent) :=
  And.decidable

/-- Same file and the byte intersection is non-empty. -/
def Overlaps (a b : FileSpan FileId) : Prop :=
  SameFile a b ∧ a.span.start < b.span.stop ∧ b.span.start < a.span.stop

/-- Same file and one span ends exactly where the other begins. -/
def Adjacent (a b : FileSpan FileId) : Prop :=
  SameFile a b ∧ (a.span.stop = b.span.start ∨ b.span.stop = a.span.start)

/-- Build from explicit coordinates; returns `none` when `start > stop`. -/
def ofBounds (file : FileId) (start stop : Nat) : Option (FileSpan FileId) :=
  (Span.Absolute.ofBounds start stop).map (⟨file, ·⟩)

/-- An empty span (length zero) at position `pos`. -/
def empty (file : FileId) (pos : Nat) : FileSpan FileId :=
  ⟨file, ⟨pos, 0⟩⟩

end FileSpan

/-- The tightest bounding span containing every element of the list.
Returns `none` for the empty list or when the list spans multiple files.
The result lies in the same file as all inputs; its start is the minimum
of all starts and its exclusive end is the maximum of all exclusive ends. -/
def hull [DecidableEq FileId] : List (FileSpan FileId) → Option (FileSpan FileId)
  | [] => none
  | first :: rest =>
    if rest.any (fun s => !decide (s.file = first.file)) then none
    else
      let start := (first :: rest).foldl (fun acc s => Nat.min acc s.span.start) first.span.start
      let stop  := (first :: rest).foldl (fun acc s => Nat.max acc s.span.stop)  first.span.stop
      some ⟨first.file, ⟨start, stop - start⟩⟩

end Silmaril.Formats.FileSpan
