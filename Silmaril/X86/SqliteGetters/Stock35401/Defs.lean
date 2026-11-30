module

public import Silmaril.X86.SqliteGetters.Defs

/-! # Field queries for the matched stock SQLite 3.54.1 LP64 profiles

Each query observes a known field of a live, correctly laid out object.
See `tools/sqlite-getters-batch-d/README.md` for the C caller domain and
the independently pinned source, header, and compiler profile receipts.
-/

@[expose] public section

namespace Silmaril.X86.SqliteGetters.Stock35401

def backupRemainingPlan : ReadPlan := .field 60 .dword
def backupPagecountPlan : ReadPlan := .field 64 .dword
def dbMutexPlan : ReadPlan := .field 24 .qword
def valueEncodingPlan : ReadPlan := .field 22 .byte
-- The 96-byte public object is immediately followed by HiddenIndexInfo.
def vtabDistinctPlan : ReadPlan := .field (96 + 16) .dword
def contextDbHandlePlan : ReadPlan := .follow 0 (.field 24 .qword)
def userDataPlan : ReadPlan := .follow 8 (.field 8 .qword)

/-- The saved remaining-page count in a stable backup snapshot, as i32 bits. -/
def backupRemainingSpec (nRemaining : BitVec 32) : Word := nRemaining.setWidth 64

/-- The saved total-page count in a stable backup snapshot, as i32 bits. -/
def backupPagecountSpec (nPagecount : BitVec 32) : Word := nPagecount.setWidth 64

def dbMutexSpec (mutex : Word) : Word := mutex

def valueEncodingSpec (enc : BitVec 8) : Word := enc.setWidth 64

def vtabDistinctSpec (eDistinct : BitVec 32) : Word := eDistinct.setWidth 64

/-- The first field is `pOut`, and the second is that value object's `db`. -/
def contextDbHandleSpec (fields : Word × Word) : Word := fields.2

/-- The first field is `pFunc`, and the second is that FuncDef's `pUserData`. -/
def userDataSpec (fields : Word × Word) : Word := fields.2

end Silmaril.X86.SqliteGetters.Stock35401
