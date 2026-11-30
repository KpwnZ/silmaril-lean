/* Probe the pinned amalgamation using its own private types and macros. */
#include "sqlite3.c"
#include <stddef.h>
#include <stdio.h>

#if !defined(__x86_64__) || __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error "expected little-endian x86-64"
#endif

_Static_assert(sizeof(void *) == 8 && sizeof(long) == 8 && sizeof(int) == 4,
               "expected SysV LP64");
_Static_assert(sizeof(((Vdbe *)0)->eVdbeState) == 1, "VDBE state width");
_Static_assert(sizeof(ynVar) == 2 && (ynVar)-1 < 0, "signed nVar width");
_Static_assert(sizeof(((Mem *)0)->flags) == 2, "Mem flags width");
_Static_assert(sizeof(((Mem *)0)->eSubtype) == 1, "Mem subtype width");
_Static_assert(offsetof(Mem, flags) + 4 <= sizeof(Mem), "wide Mem read is in bounds");
_Static_assert(sizeof(((Mem *)0)->enc) == 1 &&
               offsetof(Mem, enc) == offsetof(Mem, flags) + 2 &&
               offsetof(Mem, eSubtype) == offsetof(Mem, flags) + 3,
               "trailing byte fields in the wide Mem read");

/* offsetof cannot describe C bitfields. Compare every representation byte
   after individual writes, and require all changed bits to be in one byte. */
static int bitfield(const Vdbe *obj, size_t *offset, unsigned *mask){
  unsigned char bytes[sizeof(Vdbe)];
  memcpy(bytes, obj, sizeof(bytes));
  *mask = 0;
  for(size_t i = 0; i < sizeof(bytes); ++i){
    if(bytes[i]){
      if(*mask) return 0;
      *offset = i;
      *mask = bytes[i];
    }
  }
  return *mask != 0;
}

int main(void){
  Vdbe statement;
  size_t readonlyOffset, explainOffset;
  unsigned readonlyMask, explainMask;
  memset(&statement, 0, sizeof(statement));
  statement.readOnly = 1;
  if(!bitfield(&statement, &readonlyOffset, &readonlyMask)) return 1;
  memset(&statement, 0, sizeof(statement));
  statement.explain = 3;
  if(!bitfield(&statement, &explainOffset, &explainMask)) return 1;
  if(readonlyOffset != explainOffset || sizeof(statement) < readonlyOffset + 4 ||
     (readonlyMask & (readonlyMask - 1)) || (readonlyMask & explainMask)) return 1;

  /* The two independently assigned EXPLAIN bits must map in order. */
  memset(&statement, 0, sizeof(statement));
  statement.explain = 1;
  size_t lowOffset;
  unsigned lowMask;
  if(!bitfield(&statement, &lowOffset, &lowMask) ||
     lowOffset != explainOffset || (lowMask << 1 | lowMask) != explainMask) return 1;
  memset(&statement, 0, sizeof(statement));
  statement.explain = 2;
  size_t highOffset;
  unsigned highMask;
  if(!bitfield(&statement, &highOffset, &highMask) ||
     highOffset != explainOffset || highMask != lowMask << 1) return 1;

  printf("stmtBitsOffset=%zu\n", readonlyOffset);
  printf("readonlyShift=%u\n", (unsigned)__builtin_ctz(readonlyMask));
  printf("readonlyMask=%u\n", readonlyMask);
  printf("explainShift=%u\n", (unsigned)__builtin_ctz(explainMask));
  printf("explainMask=%u\n", explainMask);
  printf("stmtStateOffset=%zu\n", offsetof(Vdbe, eVdbeState));
  printf("runState=%u\n", (unsigned)VDBE_RUN_STATE);
  printf("bindCountOffset=%zu\n", offsetof(Vdbe, nVar));
  printf("flagsOffset=%zu\n", offsetof(Mem, flags));
  printf("subtypeOffset=%zu\n", offsetof(Mem, eSubtype));
  printf("subtypeMask=%u\n", (unsigned)MEM_Subtype);
  printf("fromBindMask=%u\n", (unsigned)MEM_FromBind);
  printf("noChangeMask=%u\n", (unsigned)(MEM_Null | MEM_Zero));
  return 0;
}
