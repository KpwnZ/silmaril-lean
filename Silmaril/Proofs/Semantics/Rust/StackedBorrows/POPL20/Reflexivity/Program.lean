module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Defs
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.LocalAdequacy.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Body

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity

open Silmaril.Semantics.Rust.StackedBorrows.POPL20

theorem sim_mod_fun_refl {fn : FunctionDef} (wf : fn.body.CodeWf) : SimModFun fn fn :=
  mod_fun_refl wf

theorem sim_mod_funs_refl {prog : FunctionEnv} (wf : ProgramWf prog) : SimModFuns prog prog :=
  fun name fn got => ⟨fn, got, rfl, sim_mod_fun_refl (wf.2 name fn got)⟩

theorem sim_mod_funs_local {fs ft : FunctionEnv} (sim : SimModFuns fs ft) :
    SimLocalFuns fs ft := by
  have lookups : SimLocalFunsLookup fs ft := fun name fn got =>
    let ⟨target, lookup, arity, _⟩ := sim name fn got
    ⟨target, lookup, arity⟩
  intro name fn got
  obtain ⟨target, lookup, arity, body⟩ := sim name fn got
  exact ⟨target, lookup, arity, body fs ft lookups⟩

theorem sim_mod_funs_insert {fs ft : FunctionEnv} {name : String} {fnS fnT : FunctionDef}
    (arity : fnS.binders.length = fnT.binders.length) (body : SimModFun fnS fnT)
    (sim : SimModFuns fs ft) : SimModFuns (fs.insert name fnS) (ft.insert name fnT) := by
  intro fnName fn got
  by_cases eq : name = fnName
  · subst fnName
    have same : fnS = fn := Option.some.inj (by simpa using got)
    cases same
    exact ⟨fnT, by simp, arity, body⟩
  · have old : fs[fnName]? = some fn := by
      simpa [Std.ExtHashMap.getElem?_insert, eq] using got
    obtain ⟨target, lookup, len, rel⟩ := sim fnName fn old
    exact ⟨target, by simpa [Std.ExtHashMap.getElem?_insert, eq] using lookup, len, rel⟩

theorem behavesProgram_insert_of_sim_mod_fun {prog : FunctionEnv} {name : String} {fnS fnT : FunctionDef}
    (wf : ProgramWf prog) (nonmain : name ≠ "main")
    (arity : fnS.binders.length = fnT.binders.length) (body : SimModFun fnS fnT)
    {obs : Observation} (behavior : BehavesProgram (prog.insert name fnT) obs) :
    BehavesProgram (prog.insert name fnS) obs := by
  obtain ⟨main, lookup, nullary⟩ := wf.1
  have hasMain : HasMain (prog.insert name fnS) :=
    ⟨main, by simpa [Std.ExtHashMap.getElem?_insert, nonmain] using lookup, nullary⟩
  exact sim_prog_sim_classical hasMain
    (sim_mod_funs_local (sim_mod_funs_insert arity body (sim_mod_funs_refl wf))) behavior

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity
