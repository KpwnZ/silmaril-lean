/* Compile-time layout evidence for the pinned LP64 profiles. */
#include "sqlite3.c"
#include <stddef.h>

#if SQLITE_VERSION_NUMBER != 3054001 || SQLITE_THREADSAFE != 1 \
    || defined(SQLITE_ENABLE_API_ARMOR) || defined(SQLITE_DEBUG) \
    || defined(SQLITE_OMIT_VIRTUALTABLE) || !defined(NDEBUG)
#error unexpected SQLite profile
#endif

_Static_assert(sizeof(void *) == 8 && sizeof(int) == 4 && sizeof(long) == 8,
               "expected SysV LP64");

#define FIELD_LAYOUT(type, field, offset, width) \
  _Static_assert(offsetof(type, field) == (offset) && \
                 sizeof(((type *)0)->field) == (width), #type "." #field)

FIELD_LAYOUT(sqlite3_backup, nRemaining, 60, 4);
FIELD_LAYOUT(sqlite3_backup, nPagecount, 64, 4);
FIELD_LAYOUT(sqlite3, mutex, 24, 8);
FIELD_LAYOUT(sqlite3_value, enc, 22, 1);
FIELD_LAYOUT(sqlite3_context, pOut, 0, 8);
FIELD_LAYOUT(sqlite3_value, db, 24, 8);
FIELD_LAYOUT(sqlite3_context, pFunc, 8, 8);
FIELD_LAYOUT(FuncDef, pUserData, 8, 8);

_Static_assert(sizeof(sqlite3_index_info) == 96, "public index-info size");
_Static_assert(_Alignof(sqlite3_index_info) % _Alignof(HiddenIndexInfo) == 0 &&
               sizeof(sqlite3_index_info) % _Alignof(HiddenIndexInfo) == 0,
               "appended HiddenIndexInfo alignment");
FIELD_LAYOUT(HiddenIndexInfo, eDistinct, 16, 4);
