module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.Complete.Defs

public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Finite request trees over retained Bit histories -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees

open OrderedExits (Bits)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K m n : Nat}

/-- Newest payload first. The original incoming Bit is the oldest. -/
abbrev History (n : Nat) := Fin n → Bool

def push (h : History n) (b : Bool) : History (n+1) := Fin.cases b h

inductive Transfer (K m : Nat)
  | jump (header : Fin (K+1)) (bit : Bool)
  | exit (index : Fin m) (bit : Bool)
  deriving DecidableEq

def Transfer.action : Transfer K m → OrderedExits.Leaf K m × Bool
  | .jump i b => (.jump i,b)
  | .exit i b => (.exit i,b)

/-- The index counts the older Bits in scope alongside the newest one.
A request evaluates a pure truth table on the retained Bits. The
reply tag chooses a subtree and its payload extends the history. -/
inductive Program (K m : Nat) : Nat → Type
  | stop {n : Nat} (action : History (n+1) → Transfer K m) : Program K m n
  | ask {n : Nat} (opcode : Bool) (query : History (n+1) → Bool)
      (left right : Program K m (n+1)) : Program K m n

/-- At each header the first node is a request. The header's incoming
Bit is the first element of its history. -/
structure Table (K m : Nat) where
  start : Fin (K+1)
  opcode : Fin (K+1) → Bool
  query : Fin (K+1) → History 1 → Bool
  left : Fin (K+1) → Program K m 1
  right : Fin (K+1) → Program K m 1

def Table.program (t : Table K m) (i : Fin (K+1)) : Program K m 0 :=
  .ask (t.opcode i) (t.query i) (t.left i) (t.right i)

def emptyHistory : History 0 := Fin.elim0

/-- Write the newest Bit as an operand. Constructor branches record
the earlier Bits for subsequent queries and terminal computations. -/
def Program.written : {n : Nat} → Program K m n → History n → Region Instr
  | _, .stop a, h => payloadCase 0 (fun b => (a (push h b)).action)
  | _, .ask op query l r, h =>
    .case (.op (.ask op) (queryTerm (fun b => query (push h b))))
      (.case (.var 1) ((l.written (push h false)).renameVars Nat.succ)
        ((l.written (push h true)).renameVars Nat.succ))
      (.case (.var 1) ((r.written (push h false)).renameVars Nat.succ)
        ((r.written (push h true)).renameVars Nat.succ))

def Table.block (t : Table K m) (i : Fin (K+1)) : Region Instr :=
  (t.program i).written emptyHistory

def Table.enter (t : Table K m) (i : Fin (K+1)) : Region Instr :=
  .cfg (.br i.val (.var 0)) (K+1) t.block

def Table.source (t : Table K m) : Region Instr := t.enter t.start

/-- A request with its query fixed by a particular history. Its
children are in tag order, then payload order. -/
inductive Plan (K m : Nat)
  | stop (action : Transfer K m)
  | ask (opcode query : Bool) (ff ft tf tt : Plan K m)
  deriving DecidableEq

def Program.close : {n : Nat} → Program K m n → History (n+1) → Plan K m
  | _, .stop a, h => .stop (a h)
  | _, .ask op query l r, h => .ask op (query h)
    (l.close (push h false)) (l.close (push h true)) (r.close (push h false)) (r.close (push h true))

def Plan.requests : Plan K m → List (Plan K m)
  | .stop _ => []
  | p@(.ask _ _ a b c d) => p :: (a.requests ++ b.requests ++ c.requests ++ d.requests)

def Table.root (t : Table K m) (j : Fin (count K)) : Plan K m :=
  let (i,b) := residualState j
  (t.program i).close (push emptyHistory b)

def Plan.dummy (K m : Nat) : Plan K m :=
  let jump : Plan K m := .stop (.jump 0 false)
  .ask false false jump jump jump jump

/-- Number specialized request occurrences from all header/input
pairs. Identical closed subtrees may use the first copy. The unused
dummy slot keeps the auxiliary block nonempty. -/
def Table.requests (t : Table K m) : List (Plan K m) :=
  (List.ofFn t.root).flatMap Plan.requests

abbrev rootSize (K : Nat) := K+1+K
abbrev workerSize (t : Table K m) := t.requests.length
abbrev size (t : Table K m) := rootSize K+1+workerSize t

def Table.worker (t : Table K m) (j : Fin (workerSize t+1)) : Plan K m :=
  (Plan.dummy K m :: t.requests).get j

def Table.index (t : Table K m) (p : Plan K m) : Fin (workerSize t+1) :=
  if h : p ∈ t.requests then ⟨t.requests.idxOf p + 1, Nat.succ_lt_succ (List.idxOf_lt_length_iff.2 h)⟩ else 0

def rootTag (t : Table K m) (i : Fin (count K)) : Fin (size t+1) := i.castAdd (workerSize t+1)
def workerTag (t : Table K m) (i : Fin (workerSize t+1)) : Fin (size t+1) := i.natAdd (count K)

def rootEntry (t : Table K m) (i : Fin (K+1)) (b : Bool) : Fin (size t+1) :=
  rootTag t (residualIndex (i,b))

def Table.route (t : Table K m) : Plan K m → ResidualAction (size t) m
  | .stop (.jump i b) => .jump (rootTag t (residualIndex (i,b)))
  | .stop (.exit i b) => .exit i b
  | p@(.ask ..) => .jump (workerTag t (t.index p))

/-- All allocated plans are requests. A fallback makes the row
constructor total even on a terminal plan. -/
def Plan.header : Plan K m → Bool × Bool × (Bool → Bool → Plan K m)
  | .stop a => (false,false,fun _ _ => .stop a)
  | .ask op q a b c d => (op,q,fun tag pl => if tag then (if pl then d else c) else if pl then b else a)

def Table.atRow (t : Table K m) (j : Fin (size t+1)) : Plan K m :=
  ((finSumFinEquiv (m := count K) (n := workerSize t+1)).symm j).elim t.root t.worker

def Table.residual (t : Table K m) : ResidualGraph (size t) m where
  opcode j := (t.atRow j).header.1
  query j := (t.atRow j).header.2.1
  action j tag pl := t.route ((t.atRow j).header.2.2 tag pl)

def Table.outlined (t : Table K m) (i : Fin (K+1)) : Region Instr :=
  t.residual.enter (rootEntry t i)

theorem Table.outlined_typed (t : Table K m) (i : Fin (K+1)) :
    ValueBranches [Bit] (t.outlined i) (Bits m) :=
  t.residual.enter_typed (rootEntry t i)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees
