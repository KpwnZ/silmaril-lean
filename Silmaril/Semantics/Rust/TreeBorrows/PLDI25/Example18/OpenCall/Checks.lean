module

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Thms

namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall

private def publicPlace : Sparse.Place := ⟨(3, -2), 8, 1⟩

private def root : Sparse.Item :=
  ⟨⟨8, [], none, .disabled⟩, fun off => if off = -2 then some ⟨.initialized, .active⟩ else none⟩

private theorem write_root (calls : List CallId) :
    ProtectedWrite.write [root] calls publicPlace = some [root] := by
  have access : ProtectedWrite.writeAt calls root.info.path root (-2) =
      some ⟨.initialized, .active⟩ := rfl
  have changeEntries : (fun off : Int =>
      if off ∈ ([-2] : List Int) then ProtectedWrite.writeAt calls root.info.path root off
      else root.entries off) = root.entries := by
    funext off
    by_cases same : off = -2
    · subst off
      exact access
    · simp [same]
  have unchanged : ProtectedWrite.writeItem calls root.info.path [-2] root = some root := by
    unfold ProtectedWrite.writeItem
    rw [ite_eq_left (by simp [access]), changeEntries]
  change List.mapM (ProtectedWrite.writeItem calls root.info.path [-2]) [root] = some [root]
  simp [List.mapM, List.mapM.loop, unchanged]

private def writer (v : Int) : Function :=
  ⟨"p", seq (.write (.var "p") (.val [.integer v])) (.val [])⟩

private theorem apply_writer (v : Int) :
    (writer v).apply (.place publicPlace) =
      seq (.write (.place publicPlace) (.val [.integer v])) (.val []) := by
  unfold writer Function.apply seq Expr.subst
  repeat (rw [WellFounded.fix_eq]; try dsimp only)
  rfl

private def table (name : String) : Option Function :=
  if name = "f" then some (writer 7) else if name = "g" then some (writer 9) else none

-- This successful body changes an allocated byte at a signed offset,
-- frames the caller, and resumes at its actual activation expression.
example {view : HeapletView} {owners : CallMap} {call : CallId} {tag : Tag}
    {cell : Sparse.Place} {loc : Location} {t s : Sparse.State}
    (initial : FramedState Eq view owners call tag cell.location loc (.reserved false) t s)
    (offSite : publicPlace.location ≠ loc)
    (publicByte : ¬ view.privateAt owners publicPlace.location)
    (targetOld : t.heap publicPlace.location = some (.integer 1))
    (sourceOld : s.heap publicPlace.location = some (.integer 1))
    (targetTree : t.blocks 3 = some [root]) (sourceTree : s.blocks 3 = some [root]) :
    let arg : Source.Result := .place publicPlace
    let t' := overwrite t publicPlace.location (.integer 7)
    let s' := overwrite s publicPlace.location (.integer 7)
    ContinuationRun (leaf table) (leaf table)
      (.inl (seq (callExpr "f" arg) (afterF cell call arg true)))
      (.inl (seq (callExpr "f" arg) (afterF cell call arg false)))
      (asThread (afterF cell call arg true)) (asThread (afterF cell call arg false)) t s t' s' ∧
    t'.heap publicPlace.location = some (.integer 7) ∧
    PreservesCaller view owners loc t s t' s' := by
  dsimp only
  have body : PublicRun table table Eq Eq view owners loc
      ((writer 7).apply (.place publicPlace)) t ((writer 7).apply (.place publicPlace)) s
      (.val []) (overwrite t publicPlace.location (.integer 7))
      (.val []) (overwrite s publicPlace.location (.integer 7)) := by
    simp only [apply_writer]
    refine .step (kT := [.letRhs none (.val [])]) (kS := [.letRhs none (.val [])])
      (.write (valueT := .integer 7) (valueS := .integer 7) rfl offSite publicByte targetOld
        sourceOld targetTree sourceTree (write_root t.calls) (write_root s.calls) rfl) ?_
    exact .step (kT := []) (kS := []) (.pure (.letPS (r := .val [.poison]) rfl)
      (.letPS (r := .val [.poison]) rfl)) (.ret (rt := .val []) (rs := .val []) rfl)
  obtain ⟨run, _, _, preserved⟩ := resume_call (restT := afterF cell call (.place publicPlace) true)
    (restS := afterF cell call (.place publicPlace) false) (show table "f" = some (writer 7) from rfl)
    (show table "f" = some (writer 7) from rfl) body initial
  exact ⟨run, by simp [overwrite], preserved⟩

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall
