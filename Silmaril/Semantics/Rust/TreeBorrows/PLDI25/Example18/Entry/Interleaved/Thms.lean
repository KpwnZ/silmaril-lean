module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Safety.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Access
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Init
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Pool
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Client
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Handoff

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved

open PhaseScheduler (Model Slot RelatedPrograms entryT entryS)
open PhaseScheduler.Peer (Keeps Policy Related StablePermit StablePools pool)
open OpenCall (Program overwrite seq)
open Scheduled (SourceContinuation)

/-- An overwrite of an allocated peer byte keeps the same fresh block. -/
theorem fresh_overwrite {s : Sparse.State} {p : Sparse.Place} {old value : Sparse.Scalar}
    {block : Block} (allocated : s.heap p.location = some old) (fresh : Allocation.FreshBlock s.heap block) :
    Allocation.FreshBlock (overwrite s p.location value).heap block :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Access.fresh_overwrite
    (p := p) allocated fresh

/-- Move an allocated disjoint peer overwrite through all remaining literal entry steps. -/
theorem transport {program : Program} {referent localBlock : Block} {p : Sparse.Place}
    {n : Nat} {first last : Slot} {v old : Sparse.Scalar}
    (otherRef : p.location.1 ≠ referent) (otherCell : p.location.1 ≠ localBlock)
    (allocated : first.2.heap p.location = some old)
    (run : Prefix program referent localBlock n first last) :
    Prefix program referent localBlock n (first.1, overwrite first.2 p.location v)
      (last.1, overwrite last.2 p.location v) ∧ Keeps p first.2 last.2 :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Access.transport
    (v := v) otherRef otherCell allocated run

/-- Every actual main reduction from a certified prefix takes its first edge and preserves the
peer permit. -/
theorem advance {program : Program} {referent localBlock : Block} {p : Sparse.Place}
    {n : Nat} {first last : Slot} {e : Source.Expr} {next : Thread} {state : Sparse.State}
    (otherRef : p.location.1 ≠ referent) (otherCell : p.location.1 ≠ localBlock)
    (permit : StablePermit p first.2) (run : Prefix program referent localBlock (n + 1) first last)
    (running : first.1 = .inl e) (step : Scheduled.Step program first.2 e next state) :
    Prefix program referent localBlock n (next, state) last ∧ Keeps p first.2 state ∧
      StablePermit p state :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Access.advance
    otherRef otherCell permit run running step

/-- The literal InitCall pair reaches the Reserved call to f in twelve actual entry steps per
side. -/
theorem literal_prefixes {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel} {view : HeapletView}
    {owners : CallMap} {t s : Sparse.State} {loc : Location} {old : Sparse.NumericTag}
    {argFT argFS argGT argGS : Source.Result}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootReferent t loc old) (rootS : RootReferent s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bound : OwnersBelow owners s.nextTag)
    (tables : Callee.ProgramRel programT programS allowed scalarRel resultRel)
    (argsF : resultRel argFT argFS) (argsG : resultRel argGT argGS)
    (writes : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zeroRel : scalarRel (.integer 0) (.integer 0)) :
    ∃ block atFT atFS,
      let m := Scheduled.model programT programS allowed scalarRel resultRel view owners s loc old block
        argFT argFS argGT argGS
      Allocation.FreshBlock s.heap block ∧
      Prefix programT loc.1 block 12 (Scheduled.initial t loc old argFT argGT true) (entryT m atFT) ∧
      Prefix programS loc.1 block 12 (Scheduled.initial s loc old argFS argGS false) (entryS m atFS) ∧
      Scheduled.Reserved m atFT atFS :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Init.literal_prefixes
    related wfT wfS rootT rootS publicByte bound tables argsF argsG writes otherBlocks zeroRel

/-- The two adjacent physical selections commute, including the resulting peer thread and
state. -/
theorem commute_store {program : Program} {ref localBlock : Block} {p : Sparse.Place}
    {s next : Sparse.State} {e out : Source.Expr} {v : Sparse.Scalar} {rest : Source.Expr}
    {actualPeer : Thread} {actualState : Sparse.State}
    (otherRef : p.location.1 ≠ ref) (otherCell : p.location.1 ≠ localBlock)
    (permit : StablePermit p s)
    (main : Source.PrimStep (Head program ref localBlock) e s out next [])
    (actual : Scheduled.Step program s (seq (Callee.store p v) rest) actualPeer actualState) :
    actualPeer = .inl (seq (.val [.poison]) rest) ∧ actualState = overwrite s p.location v ∧
    Concurrent.PoolSteps (Scheduled.Step program)
      (pool (.inl e, s) (.inl (seq (Callee.store p v) rest))) [0, 1]
      (pool (asThread out, overwrite next p.location v) actualPeer) ∧
    Concurrent.PoolSteps (Scheduled.Step program)
      (pool (.inl e, s) (.inl (seq (Callee.store p v) rest))) [1, 0]
      (pool (asThread out, overwrite next p.location v) actualPeer) ∧
    StablePermit p (overwrite next p.location v) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Pool.commute_store
    otherRef otherCell permit main actual

/-- Insert one peer store at any cut of the literal entry prefix. -/
theorem insert_store {program : Program} {ref localBlock : Block} {p : Sparse.Place}
    {n k : Nat} {a b : Slot} (v : Sparse.Scalar) (rest : Source.Expr)
    (otherRef : p.location.1 ≠ ref) (otherCell : p.location.1 ≠ localBlock)
    (permit : StablePermit p a.2) (run : Prefix program ref localBlock n a b) (bound : k ≤ n) :
    Concurrent.PoolSteps (Scheduled.Step program)
      (pool a (.inl (seq (Callee.store p v) rest)))
      (List.replicate k 0 ++ [1] ++ List.replicate (n - k) 0)
      (pool (b.1, overwrite b.2 p.location v) (.inl (seq (.val [.poison]) rest))) ∧
    StablePermit p (overwrite b.2 p.location v) ∧
    (overwrite b.2 p.location v).heap p.location = some v :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Pool.insert_store
    v rest otherRef otherCell permit run bound

/-- Execute a live peer store between InitCall and allocation on both sides and reach the
physical Reserved adapter relation. -/
theorem literal_interleaving {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel} {view : HeapletView}
    {owners : CallMap} {t s : Sparse.State} {loc : Location} {old : Sparse.NumericTag}
    {argFT argFS argGT argGS : Source.Result} {peer : Sparse.Place}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootReferent t loc old) (rootS : RootReferent s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bound : OwnersBelow owners s.nextTag)
    (tables : Callee.ProgramRel programT programS allowed scalarRel resultRel)
    (argsF : resultRel argFT argFS) (argsG : resultRel argGT argGS)
    (writes : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zeroRel : scalarRel (.integer 0) (.integer 0))
    (permitT : StablePermit peer t) (permitS : StablePermit peer s)
    (otherRef : peer.location.1 ≠ loc.1) (publicPeer : ¬ view.privateAt owners peer.location)
    (calleeAway : ∀ q, allowed q → peer.location.1 ≠ q.location.1)
    (beforeT : t.heap peer.location = some (.integer 1))
    (beforeS : s.heap peer.location = some (.integer 1))
    (written : scalarRel (.integer 2) (.integer 2)) :
    ∃ block atFT atFS,
      let m := Scheduled.model programT programS allowed scalarRel resultRel view owners s loc old block
        argFT argFS argGT argGS
      let initialPeer : Thread := .inl (seq (Callee.store peer (.integer 2)) (.val []))
      let nextPeer : Thread := .inl (seq (.val [.poison]) (.val []))
      let target := pool (Scheduled.initial t loc old argFT argGT true) initialPeer
      let source := pool (Scheduled.initial s loc old argFS argGS false) initialPeer
      let targetAfter := pool (entryT m atFT) nextPeer
      let sourceAfter := pool (entryS m atFS) nextPeer
      let schedule := [0, 1] ++ List.replicate 11 0
      Policy m peer ∧ PhaseScheduler.RelatedPrograms m ∧
      Concurrent.PoolSteps (Scheduled.Step programT) target schedule targetAfter ∧
      Concurrent.PoolSteps (Scheduled.Step programS) source schedule sourceAfter ∧
      targetAfter.state.heap peer.location = some (.integer 2) ∧
      sourceAfter.state.heap peer.location = some (.integer 2) ∧
      StablePools m peer targetAfter sourceAfter :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Client.literal_interleaving
    related wfT wfS rootT rootS publicByte bound tables argsF argsG writes otherBlocks zeroRel
    permitT permitS otherRef publicPeer calleeAway beforeT beforeS written

/-- For the admitted source continuation grammar, transport each combined-runtime step to
Activation at the same slot and endpoint. -/
theorem transport_suffix {m : Model} (programs : RelatedPrograms m)
    {start last : Example18.Pool} {schedule : List Nat}
    (syntaxOk : ∀ {i : Nat} {e : Source.Expr}, start.threads[i]? = some (.inl e) → SourceContinuation m e)
    (steps : Concurrent.PoolSteps (Scheduled.Step m.sourceProgram) start schedule last) :
    Concurrent.PoolSteps (Activation.Step m.sourceProgram) start schedule last ∧
      (∀ {i : Nat} {e : Source.Expr}, last.threads[i]? = some (.inl e) → SourceContinuation m e) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Handoff.transport_suffix
    programs syntaxOk steps

/-- Transport combined-runtime source pool safety through an actual two-slot schedule to an
admitted handoff. -/
theorem source_handoff_safe {m : Model} (programs : RelatedPrograms m)
    {initial handoff : Example18.Pool} {schedule : List Nat}
    (steps : Concurrent.PoolSteps (Scheduled.Step m.sourceProgram) initial schedule handoff)
    (grammar : ∀ {i : Nat} {e : Source.Expr}, handoff.threads[i]? = some (.inl e) → SourceContinuation m e)
    (safe : Concurrent.PoolSafe (Scheduled.Step m.sourceProgram) initial) :
    Concurrent.PoolSafe (Activation.Step m.sourceProgram) handoff :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Handoff.source_handoff_safe
    programs steps grammar safe

/-- The Reserved source caller and the remaining related peer script satisfy the continuation
grammar. -/
theorem reserved_peer_grammar {m : Model} {p : Sparse.Place} {s : Sparse.State} {peerT peerS : Thread}
    (peer : Related m.scalarRel p peerT peerS) {i : Nat} {e : Source.Expr}
    (lookup : (pool (entryS m s) peerS).threads[i]? = some (.inl e)) :
    SourceContinuation m e :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Handoff.reserved_peer_grammar
    peer lookup

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved
