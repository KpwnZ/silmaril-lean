module

public import Silmaril.X86.SqliteGetters.Guarded.Defs
public import Silmaril.X86.SqliteGetters.Guarded.Stock35401.Layout

/-! # Stock SQLite 3.54.1 getter contracts

The handwritten queries use the field offsets and bit layout checked by the
two stock compilers. A wide span represents one little-endian snapshot.
See `tools/sqlite-getters-batch-e/README.md` for the C object domain.
-/

@[expose] public section

namespace Silmaril.X86.SqliteGetters.Guarded.Stock35401

open MemEvent (Event)

inductive Query where
  | stmtReadonly | stmtIsExplain | stmtBusy | bindParameterCount
  | valueSubtype | valueFromBind | valueNoChange
  deriving DecidableEq

inductive Compiler where
  | gcc | clang
  deriving DecidableEq

def Query.spec (query : Query) (arg : Word) (snapshot : BitVec 32) : Word :=
  match query with
  | .stmtReadonly => if arg = 0 then 1 else (snapshot >>> Layout.readonlyShift &&&
      BitVec.ofNat 32 (Layout.readonlyMask >>> Layout.readonlyShift)).setWidth 64
  | .stmtIsExplain => if arg = 0 then 0 else (snapshot >>> Layout.explainShift &&&
      BitVec.ofNat 32 (Layout.explainMask >>> Layout.explainShift)).setWidth 64
  | .stmtBusy => if arg ≠ 0 ∧ (snapshot.setWidth 8 : Byte) = BitVec.ofNat 8 Layout.runState then 1 else 0
  | .bindParameterCount =>
    if arg = 0 then 0 else ((snapshot.setWidth 16).signExtend 32).setWidth 64
  | .valueSubtype =>
    if snapshot &&& BitVec.ofNat 32 Layout.subtypeMask = 0 then 0 else (snapshot >>> 24).setWidth 64
  | .valueFromBind => if snapshot &&& BitVec.ofNat 32 Layout.fromBindMask ≠ 0 then 1 else 0
  | .valueNoChange => if snapshot &&& BitVec.ofNat 32 Layout.noChangeMask = BitVec.ofNat 32 Layout.noChangeMask then 1 else 0

def Query.Ready (query : Query) (m : MState) (snapshot : BitVec 32) : Prop :=
  let arg := m.core.read .rdi
  let span := fun offset width value => ReadSpan m.memory arg offset width value
  match query with
  | .stmtReadonly | .stmtIsExplain => arg ≠ 0 → span Layout.stmtBitsOffset 4 (snapshot.setWidth 64)
  | .stmtBusy => arg ≠ 0 → span Layout.stmtStateOffset 1 (snapshot.setWidth 64)
  | .bindParameterCount => arg ≠ 0 → span Layout.bindCountOffset 2 (snapshot.setWidth 64)
  | .valueSubtype =>
    span (Layout.flagsOffset + 1) 1 ((snapshot >>> 8).setWidth 64) ∧
      (snapshot &&& BitVec.ofNat 32 Layout.subtypeMask ≠ 0 → span Layout.subtypeOffset 1 ((snapshot >>> 24).setWidth 64))
  | .valueFromBind | .valueNoChange => span Layout.flagsOffset 4 (snapshot.setWidth 64)

def Query.trace (query : Query) (cc : Compiler) (m : MState) (snapshot : BitVec 32) : List Event :=
  let read := fieldRead m
  let stmt := fun offset width =>
    if m.core.read .rdi = 0 then [] else [read offset width]
  let pick := fun gccWidth => if cc = .gcc then gccWidth else 4
  (match query with
   | .stmtReadonly | .stmtIsExplain => stmt Layout.stmtBitsOffset (pick 1)
   | .stmtBusy => stmt Layout.stmtStateOffset 1
   | .bindParameterCount => stmt Layout.bindCountOffset 2
   | .valueSubtype =>
     read (Layout.flagsOffset + 1) 1 :: (if snapshot &&& BitVec.ofNat 32 Layout.subtypeMask = 0 then [] else [read Layout.subtypeOffset 1])
   | .valueFromBind => [read Layout.flagsOffset (pick 1)]
   | .valueNoChange => [read Layout.flagsOffset (pick 2)]) ++ [returnRead m]

def Query.maxReads : Query → Nat
  | .valueSubtype => 2
  | _ => 1

def Query.maxSteps : Query → Nat
  | .stmtReadonly | .stmtIsExplain | .stmtBusy => 7
  | .bindParameterCount | .valueSubtype => 5
  | .valueFromBind => 4
  | .valueNoChange => 6

def Query.clobbersRCX (query : Query) (cc : Compiler) : Bool :=
  query == .valueNoChange && cc == .clang

def Query.Correct (query : Query) (cc : Compiler) (body : Body) : Prop :=
  ∀ {bias m exit snapshot}, Mapped body bias m → PureLeaf.CallReady m exit →
    query.Ready m snapshot →
    Observes body bias m exit (query.spec (m.core.read .rdi) snapshot)
      (query.trace cc m snapshot) query.maxReads query.maxSteps (query.clobbersRCX cc)

/-- On the same field snapshot and argument nullness, both linked functions reach
the same ABI result, each with its own read trace and scratch-register frame. -/
def Query.Agree (query : Query) (gccBody clangBody : Body) : Prop :=
  ∀ {gccBias clangBias gccState clangState gccExit clangExit snapshot},
    (gccState.core.read .rdi = 0 ↔ clangState.core.read .rdi = 0) →
    Mapped gccBody gccBias gccState → Mapped clangBody clangBias clangState →
    PureLeaf.CallReady gccState gccExit → PureLeaf.CallReady clangState clangExit →
    query.Ready gccState snapshot → query.Ready clangState snapshot →
    let value := query.spec (gccState.core.read .rdi) snapshot
    Observes gccBody gccBias gccState gccExit value (query.trace .gcc gccState snapshot)
      query.maxReads query.maxSteps (query.clobbersRCX .gcc) ∧
    Observes clangBody clangBias clangState clangExit value (query.trace .clang clangState snapshot)
      query.maxReads query.maxSteps (query.clobbersRCX .clang)

end Silmaril.X86.SqliteGetters.Guarded.Stock35401
