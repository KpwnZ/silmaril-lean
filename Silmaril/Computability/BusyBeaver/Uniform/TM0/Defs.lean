module

public import Silmaril.Computability.BusyBeaver.Uniform.Bootstrap.Defs
public import Silmaril.Computability.BusyBeaver.Composition.Compiler.Defs

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.TableCode

open Turing
open Composition.Compiler hiding encode decode

/-- An indexed TM0 body, its entry state, and the encoding of tape symbols. -/
structure TM0Body (A : Type) where
  table : TableCode
  start : Nat
  symbol : A → Nat

/-- Extract a numerical transition table from the supplied control and alphabet lists.
The lists are used in order and may contain repeated entries. -/
def TM0Body.ofLists {A L : Type} [Inhabited A] [Inhabited L] [DecidableEq A] [DecidableEq L]
    (m : TM0.Machine A L) (labels : List L) (symbols : List A) : TM0Body A :=
  let states := controls labels
  let body := indexed (blankMachine m (default : A)) states symbols
  ⟨encode body, (Composition.Compiler.encode states (.read default)).val,
    fun a => (Composition.Compiler.encode symbols a).val⟩

/-- Install the supplied TM0 input on the blank tape and enter the extracted body.
An empty input is installed as a single blank. -/
def TM0Body.withInput {A : Type} [Inhabited A] (b : TM0Body A) (xs : List A) : TableCode :=
  b.table.load b.start ((if xs.isEmpty then [default] else xs).map b.symbol)

end Silmaril.Computability.BusyBeaver.TableCode
