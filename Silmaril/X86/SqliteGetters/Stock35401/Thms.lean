module

public import Silmaril.X86.SqliteGetters.Stock35401.Defs
import Silmaril.X86.SqliteGetters.Thms

/-! Exact final-ELF getter entries. Replay checks this table against the pinned images. -/

@[expose] public section

namespace Silmaril.X86.SqliteGetters.Stock35401

def gcc_sqlite3_backup_remaining_body : Body := ⟨0x26b50, [0x8b, 0x47, 0x3c, 0xc3]⟩

theorem gcc_sqlite3_backup_remaining :
    backupRemainingPlan.Correct backupRemainingSpec gcc_sqlite3_backup_remaining_body :=
  readPlan_sound (maxReads := 1) (by decide +kernel)

def gcc_sqlite3_backup_pagecount_body : Body := ⟨0x26b60, [0x8b, 0x47, 0x40, 0xc3]⟩

theorem gcc_sqlite3_backup_pagecount :
    backupPagecountPlan.Correct backupPagecountSpec gcc_sqlite3_backup_pagecount_body :=
  readPlan_sound (maxReads := 1) (by decide +kernel)

def gcc_sqlite3_db_mutex_body : Body := ⟨0x280d0, [0x48, 0x8b, 0x47, 0x18, 0xc3]⟩

theorem gcc_sqlite3_db_mutex :
    dbMutexPlan.Correct dbMutexSpec gcc_sqlite3_db_mutex_body :=
  readPlan_sound (maxReads := 1) (by decide +kernel)

def gcc_sqlite3_value_encoding_body : Body := ⟨0x26de0, [0x0f, 0xb6, 0x47, 0x16, 0xc3]⟩

theorem gcc_sqlite3_value_encoding :
    valueEncodingPlan.Correct valueEncodingSpec gcc_sqlite3_value_encoding_body :=
  readPlan_sound (maxReads := 1) (by decide +kernel)

def gcc_sqlite3_vtab_distinct_body : Body := ⟨0x27ae0, [0x8b, 0x47, 0x70, 0xc3]⟩

theorem gcc_sqlite3_vtab_distinct :
    vtabDistinctPlan.Correct vtabDistinctSpec gcc_sqlite3_vtab_distinct_body :=
  readPlan_sound (maxReads := 1) (by decide +kernel)

def gcc_sqlite3_context_db_handle_body : Body := ⟨0x270c0, [0x48, 0x8b, 0x07, 0x48, 0x8b, 0x40, 0x18, 0xc3]⟩

theorem gcc_sqlite3_context_db_handle :
    contextDbHandlePlan.Correct contextDbHandleSpec gcc_sqlite3_context_db_handle_body :=
  readPlan_sound (maxReads := 2) (by decide +kernel)

def gcc_sqlite3_user_data_body : Body := ⟨0x270b0, [0x48, 0x8b, 0x47, 0x08, 0x48, 0x8b, 0x40, 0x08, 0xc3]⟩

theorem gcc_sqlite3_user_data :
    userDataPlan.Correct userDataSpec gcc_sqlite3_user_data_body :=
  readPlan_sound (maxReads := 2) (by decide +kernel)

def clang_sqlite3_backup_remaining_body : Body := ⟨0x17940, [0x8b, 0x47, 0x3c, 0xc3]⟩

theorem clang_sqlite3_backup_remaining :
    backupRemainingPlan.Correct backupRemainingSpec clang_sqlite3_backup_remaining_body :=
  readPlan_sound (maxReads := 1) (by decide +kernel)

def clang_sqlite3_backup_pagecount_body : Body := ⟨0x17950, [0x8b, 0x47, 0x40, 0xc3]⟩

theorem clang_sqlite3_backup_pagecount :
    backupPagecountPlan.Correct backupPagecountSpec clang_sqlite3_backup_pagecount_body :=
  readPlan_sound (maxReads := 1) (by decide +kernel)

def clang_sqlite3_db_mutex_body : Body := ⟨0x22fa0, [0x48, 0x8b, 0x47, 0x18, 0xc3]⟩

theorem clang_sqlite3_db_mutex :
    dbMutexPlan.Correct dbMutexSpec clang_sqlite3_db_mutex_body :=
  readPlan_sound (maxReads := 1) (by decide +kernel)

def clang_sqlite3_value_encoding_body : Body := ⟨0x17f80, [0x0f, 0xb6, 0x47, 0x16, 0xc3]⟩

theorem clang_sqlite3_value_encoding :
    valueEncodingPlan.Correct valueEncodingSpec clang_sqlite3_value_encoding_body :=
  readPlan_sound (maxReads := 1) (by decide +kernel)

def clang_sqlite3_vtab_distinct_body : Body := ⟨0x20d10, [0x8b, 0x47, 0x70, 0xc3]⟩

theorem clang_sqlite3_vtab_distinct :
    vtabDistinctPlan.Correct vtabDistinctSpec clang_sqlite3_vtab_distinct_body :=
  readPlan_sound (maxReads := 1) (by decide +kernel)

def clang_sqlite3_context_db_handle_body : Body := ⟨0x19180, [0x48, 0x8b, 0x07, 0x48, 0x8b, 0x40, 0x18, 0xc3]⟩

theorem clang_sqlite3_context_db_handle :
    contextDbHandlePlan.Correct contextDbHandleSpec clang_sqlite3_context_db_handle_body :=
  readPlan_sound (maxReads := 2) (by decide +kernel)

def clang_sqlite3_user_data_body : Body := ⟨0x19170, [0x48, 0x8b, 0x47, 0x08, 0x48, 0x8b, 0x40, 0x08, 0xc3]⟩

theorem clang_sqlite3_user_data :
    userDataPlan.Correct userDataSpec clang_sqlite3_user_data_body :=
  readPlan_sound (maxReads := 2) (by decide +kernel)

end Silmaril.X86.SqliteGetters.Stock35401
