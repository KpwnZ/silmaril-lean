# Standard-frame leaf certificates

Unoptimized GCC and Clang builds wrap a leaf body in the frame-pointer
prologue and epilogue:

| Bytes | Instruction |
| --- | --- |
| `55` | `push rbp` |
| `48 89 E5` | `mov rbp, rsp` |
| … | body |
| `5D` | `pop rbp` |
| `C3` | `ret` |

`Silmaril.X86.FramedLeaf.check` accepts exactly this shape around a body of
`PureLeaf.RegisterOp` operations, under the forms and CMP rule of
[register mode](sqlite-pure-translation.md#register-mode). The prologue stores
RBP below the entry stack pointer, so these functions are not register-only,
and the topic sits beside `Silmaril.X86.PureLeaf` rather than inside it.
[Definitions](../../Silmaril/X86/FramedLeaf/Defs.lean) ·
[Contract](../../Silmaril/X86/FramedLeaf/Contract/Defs.lean) ·
[Theorems](../../Silmaril/X86/FramedLeaf/Thms.lean) ·
[SQLite tests](../../Silmaril/X86/FramedLeaf/Tests.lean)

## Contract

The premises are `PureLeaf.EntryMapped` and `PureLeaf.CallReady`, plus
`FrameReady` for the **frame slot**, the eight bytes below the entry RSP. The
slot must be readable and writable, and apart from the function bytes so that
the push cannot change an instruction fetched later.

`check_sound` gives `Correct f ops`: an `AccessReturn` trace on `X86.Ext` that
lists the data accesses of every step before the first return. The push stores
the slot, the `mov` and the body operations access no data, the pop loads the
slot, and the return loads the return word. The final state is
`finish m exit (evalRegisterOps ops (enter m.core))`:

- the body's register and flag effects, computed from `enter`, where RSP and
  RBP both hold the slot address;
- RBP restored, RSP past the return word and RIP at the exit;
- memory `savedMemory m`, where the slot still holds the caller's RBP.

| Theorem | Statement |
| --- | --- |
| `check_relates` | Acceptance relates the whole decoded suffix to the prologue, the operations and the epilogue |
| `check_sound` | Acceptance gives `Correct` |
| `Correct.result` | `ResultCorrect`: the call returns, writes only the slot, restores RBP and has the given i32 result |
| `AccessReturn.returns` | An access trace is an `Ext.Returns` run |
| `AccessReturn.ofFirstReturn` | A `PureLeaf.FirstReturn` trace is an access trace with no access before the return |

The theorems use only `propext`, `Classical.choice` and `Quot.sound`.

## SQLite example

The tests take `sqlite3_threadsafe` and `sqlite3_libversion_number` from the
SQLite 3.54.1 default x86-64 `-O0` corpus variant, at the link-time addresses
pinned in `Silmaril.Elf.Corpus.SqliteBuildQueries.Equivalence`. Both bodies are
one `mov eax, imm32`. `threadsafeO0_result` and `versionO0_result` state that
every call returns 1 and 3054001. The register-only checker rejects the same
bytes. The standard-frame checker rejects a frame-free body and a wrong
immediate.

```sh
lake build --wfail +Silmaril.X86.FramedLeaf.Tests
```

## Scope

The checker requires the exact prologue, epilogue and body forms above, with
a complete canonical decode and no trailing instruction. It rejects `leave`,
stack adjustments, argument or local spills such as `mov [rbp-4], edi`, any
other data access, branches and calls. Body operations that read RSP or RBP
see the slot address. The [leaf bundle](sqlite-leaf-bundle.md#framed--o0-bodies)
accepts framed register bodies, and its Lean checks translate the gcc `-O0`
`sqlite3_threadsafe` row. The `sqlite-pure-propose` producer does not emit
framed bodies, and the replayed bundle fixture still abstains on that row.
