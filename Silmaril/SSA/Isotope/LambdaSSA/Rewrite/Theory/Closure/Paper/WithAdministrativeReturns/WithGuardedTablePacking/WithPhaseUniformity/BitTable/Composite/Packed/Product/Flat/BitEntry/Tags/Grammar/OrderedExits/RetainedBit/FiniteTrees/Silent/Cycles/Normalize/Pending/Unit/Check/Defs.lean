module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Defs
public import Mathlib.Data.Finset.Basic

/-! # Worklist comparison of literal Unit tables -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check

variable {N M m : Nat}

abbrev Pair (N M : Nat) := Fin N × Fin M
abbrev Task (N M m : Nat) := ResidualAction N m × ResidualAction M m

inductive Step (N M : Nat)
  | clash
  | done
  | requests (pair : Pair N M)
  deriving DecidableEq

/-- Match the terminal actions exactly and recover the indices of a
pair of request rows. -/
def classify : Task N M m → Step N M
  | (.exit e b, .exit e' b') => if e = e' ∧ b = b' then .done else .clash
  | (.jump i, .jump j) =>
    Fin.cases
      (Fin.cases .done (fun _ => .clash) j)
      (fun p => Fin.cases .clash (fun q => .requests (p,q)) j) i
  | _ => .clash

def replies (g : UnitTable N m) (h : UnitTable M m) (p : Pair N M) : List (Task N M m) :=
  [(g.reply p.1 false false, h.reply p.2 false false), (g.reply p.1 false true, h.reply p.2 false true),
   (g.reply p.1 true false, h.reply p.2 true false), (g.reply p.1 true true, h.reply p.2 true true)]

open Paper.WithCaseBind.BitQuery (Event)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)

/-- The input and completed exchanges leading to the current pair. -/
structure Item (N M m : Nat) where
  task : Task N M m
  input : Bool
  reversed : List Event

def Item.word (item : Item N M m) : Word := FreeMonoid.ofList item.reversed.reverse

def root (a : Bool → ResidualAction N m) (b : Bool → ResidualAction M m) (q : Bool) : Item N M m :=
  ⟨(a q,b q),q,[]⟩

def branch (g : UnitTable N m) (h : UnitTable M m) (p : Pair N M) (item : Item N M m)
    (tag pl : Bool) : Item N M m :=
  ⟨(g.reply p.1 tag pl,h.reply p.2 tag pl),item.input,
    event (g.opcode p.1) (g.query p.1) (tag,pl) :: item.reversed⟩

def schedule (g : UnitTable N m) (h : UnitTable M m) (p : Pair N M) (item : Item N M m) :
    List (Item N M m) :=
  [branch g h p item false false, branch g h p item false true,
   branch g h p item true false, branch g h p item true true]

inductive Result (N M m : Nat)
  | accept
  | mismatch (item : Item N M m)
  | exhausted

def Result.isAccept : Result N M m → Bool
  | .accept => true
  | _ => false

/-- Process both seeds with one visited set. Expanding a fresh request
pair puts its four replies on the frontier. -/
def runWith (inspect : Task N M m → Step N M) (g : UnitTable N m) (h : UnitTable M m) :
    Nat → Finset (Pair N M) → List (Item N M m) → Result N M m
  | _, _, [] => .accept
  | 0, _, _ :: _ => .exhausted
  | fuel+1, seen, item :: rest =>
    match inspect item.task with
    | .clash => .mismatch item
    | .done => runWith inspect g h fuel seen rest
    | .requests p =>
      if p ∈ seen then runWith inspect g h fuel seen rest
      else if g.opcode p.1 = h.opcode p.2 ∧ g.query p.1 = h.query p.2 then
        runWith inspect g h fuel (insert p seen) (schedule g h p item ++ rest)
      else .mismatch item

abbrev run (g : UnitTable N m) (h : UnitTable M m) :=
  runWith classify g h

def searchWith (inspect : Task N M m → Step N M) (g : UnitTable N m) (h : UnitTable M m)
    (a : Bool → ResidualAction N m) (b : Bool → ResidualAction M m) : Result N M m :=
  runWith inspect g h (2 + 4*(N*M)) ∅ [root a b false, root a b true]

abbrev search (g : UnitTable N m) (h : UnitTable M m) :=
  searchWith classify g h

/-- A total executable comparison. There are two initial obligations
and at most four new ones for each request pair in the finite product. -/
def compare (g : UnitTable N m) (h : UnitTable M m)
    (a : Bool → ResidualAction N m) (b : Bool → ResidualAction M m) : Bool :=
  (search g h a b).isAccept

/-- An outcome at the end of the completed exchange word. -/
inductive Observed (m : Nat)
  | pending (opcode query : Bool)
  | returned (exit : Fin m) (payload : Bool)
  deriving DecidableEq

open TwoExitPoll (encodeBit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (bit)

def Observed.outcome : Observed m → Except RequestTag TwoExitPoll.Result
  | .pending op q => .error (op,q)
  | .returned e b => .ok (e.val,encodeBit (bit b))

def peek (g : UnitTable N m) : ResidualAction N m → Option (Observed m)
  | .exit e b => some (.returned e b)
  | .jump j => Fin.cases none (fun i => some (.pending (g.opcode i) (g.query i))) j

structure Witness (m : Nat) where
  input : Bool
  word : Word
  observation : Observed m
  onLeft : Bool

def witnessAt (g : UnitTable N m) (h : UnitTable M m) (item : Item N M m) : Option (Witness m) :=
  match peek g item.task.1 with
  | some x => some ⟨item.input,item.word,x,true⟩
  | none => (peek h item.task.2).map (fun x => ⟨item.input,item.word,x,false⟩)

/-- Return the first distinguishing outcome found by the same
bounded worklist. The proof rules out fuel exhaustion. -/
def counterexample (g : UnitTable N m) (h : UnitTable M m)
    (a : Bool → ResidualAction N m) (b : Bool → ResidualAction M m) : Option (Witness m) :=
  match search g h a b with
  | .mismatch item => witnessAt g h item
  | _ => none

def Witness.DistinguishesRegions (w : Witness m) (left right : Region Instr) : Prop :=
  let result := (w.observation.outcome,w.word)
  if w.onLeft then
    result ∈ (observe left w.input).outcomes ∧ result ∉ (observe right w.input).outcomes
  else
    result ∈ (observe right w.input).outcomes ∧ result ∉ (observe left w.input).outcomes

def Witness.Distinguishes (w : Witness m) (g : UnitTable N m) (h : UnitTable M m)
    (a : Bool → ResidualAction N m) (b : Bool → ResidualAction M m) : Prop :=
  w.DistinguishesRegions (g.enter a) (h.enter b)


end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check
