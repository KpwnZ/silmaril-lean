# SQLite build-query equivalence answers

The [build-query problems](../../corpus/sqlite/equivalence/build-queries/README.md)
compare `sqlite3_libversion_number` and `sqlite3_threadsafe` across seven pairs
of pinned SQLite shared objects. Each problem asks for both functions' bytes in
their ELF files and for both placements to implement the same `int` constant at
the System V boundary on `Open.isa`. `Equivalence.Answers.Thms` answers all
seven with `@[solves]`.
[Problems](../../Silmaril/Elf/Corpus/SqliteBuildQueries/Equivalence/Defs.lean) ·
[Answers](../../Silmaril/Elf/Corpus/SqliteBuildQueries/Equivalence/Answers/Thms.lean)

| Problem | Left | Right | Constant |
| --- | --- | --- | ---: |
| `versionOptimization` | 3.54.1 default `-O0` | 3.54.1 default `-O2` | 3054001 |
| `threadsafeOptimization` | 3.54.1 default `-O0` | 3.54.1 default `-O2` | 1 |
| `versionStripping` | default `-O2` unstripped | default `-O2` stripped | 3054001 |
| `threadsafeStripping` | default `-O2` unstripped | default `-O2` stripped | 1 |
| `versionConfiguration` | default `-O2` | small `-O2` | 3054001 |
| `smallThreadsafeOptimization` | small `-O0` | small `-O2` | 0 |
| `threadsafeRelease` | 3.50.4 default `-O0` | 3.54.1 default `-O2` | 1 |

## Proof

The `CodeAt` facts were already in `Equivalence.Thms`. Two lemmas prove the
`SysV.Implements` obligations for an instruction `i` that leaves the constant in
EAX and changes no other general register, such as `mov eax, imm32` or
`xor eax, eax`:

- `flat_implements`: `i; ret` with a zero-byte frame, the `-O2` bodies;
- `framed_implements`: `push rbp; mov rbp, rsp; i; pop rbp; ret` with the
  eight-byte frame of the saved RBP, the `-O0` bodies.

From every System V call entry, the open machine reaches the first return with
the constant in EAX and RSP past the return word. The callee-saved registers
are restored, and memory changes only in the frame. Each `X86.Ext` step is an
open step. Every earlier state has its stack pointer at or eight bytes below the
entry's, so it is not a returned state, whatever the return address is. Each of
the ten placements applies one lemma, and the kernel checks its decodes.
[Lemmas](../../Silmaril/Proofs/Elf/Corpus/SqliteBuildQueries/Equivalence/Leaves.lean)

```sh
lake build --wfail +Silmaril.Elf.Corpus.SqliteBuildQueries.Equivalence.Answers.Thms
```

The answers use only `propext`, `Classical.choice` and `Quot.sound`.

## Scope

These are facts about the handwritten `X86.Ext` model under `Open.isa`, not
about hardware, and they cover only these constant bodies. The formal-function
catalog in `corpus/measurements/formal-functions/checks.json` pins the problem
modules and the build-query README. Both still describe the problems as
unproved, and the corpus and explorer tools accept only that catalog status.
Recording the answers there needs a reviewed catalog update.
