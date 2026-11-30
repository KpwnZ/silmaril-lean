# Experimental typed choice-trace VM

`Trace.Typed.run` checks a finite completed history of decoded `Data.AdmissibleHistory.Request` calls.
The fragment admits `HGETALL key` and `SPOP key count`, with explicit `0 ≤ count < 2^63`.
The existing `Trace.scSchedule?` checks event and occurrence validity and picks zero-based indices
into the remaining calls in client program order. Local witnesses follow that selected order.
[Trace VM #5861](https://github.com/hiloopai/silmaril-lean/pull/5861) ·
[Framed histories #6205](https://github.com/hiloopai/silmaril-lean/pull/6205) ·
[Clean wire EXEC #6226](https://github.com/hiloopai/silmaril-lean/pull/6226)

- A `hashOrder` witness lists field/value pairs, including their bytes. The checker verifies a
  permutation of the live bindings and emits the flat field/value array in witness order.
- A `sample` witness lists live set members without repetition. The landed set handler checks the
  length `min count cardinality`, emits the array in witness order and removes the sampled members.
  Popping all members removes the key. A missing key or a zero count on a set yields an empty array.
- A wrong-type lookup yields the landed error and preserves the store. The witness still needs the
  command's constructor, and the handler ignores its contents in that case.

`initialStore` interprets a finite list of byte-key bindings as `Data.Store`, with absent keys
defaulting to `none` and the last binding winning. `initialStore_snoc` identifies appending a
binding with `Data.Store.write`. All typed values are allowed in the list.
The runner works directly on the logical lookup function and adds only finite per-call updates.
It returns the entire final lookup function along with the identified serial log. Each generated
array or error is checked against the caller-supplied `Completed.reply` at the original occurrence
ID. The function is queried only at scheduled IDs. Both choice lists have exactly one entry per call
on success. Lean lists bound the calls, bindings, bytes and
witnesses, with no additional fixed VM cap beyond the count guard. SPOP samples are bounded by the
live set size, and HGETALL witnesses by the live hash size. The model assumes an expiry-free
standalone database and the landed handlers' resource and representation premises.

`run_replay` gives equivalence to `Data.AdmissibleHistory.replay` for a fixed schedule on this
fragment. `run_sound` and `run_complete` apply the landed replay theorems to the same concrete log
and whole final store. Completeness ranges over all admissible closed completed histories in the
fragment from the specified initial bindings, including the empty history. These results concern
the decoded typed relation. Byte framing, transaction wrappers, wall-clock constraints, network
delivery, sampling distributions and refinement to Redis OSS are outside this experiment.
[Definitions](../../../../Silmaril/Servers/Redis/Trace/Typed/Defs.lean) ·
[Theorems](../../../../Silmaril/Servers/Redis/Trace/Typed/Thms.lean) ·
[Evidence shard](typed-choice-trace.toml)

The executable fixture checks two witness lists for the same schedule, reversing the hash reply
and changing the set survivor. A second schedule interleaves the same completed calls differently.
The fixture rejects a duplicate sample, a member removed by an earlier pop, a mismatch with the
recorded reply, a client-order violation and trailing witnesses. Small checks cover a missing set,
zero and out-of-range counts, wrong-type replies and removal of the final set member.
[Runnable fixture](../../../../tools/redis-trace/TypedDemo.lean)

```sh
lake build --wfail +Silmaril.Servers.Redis.Trace.Typed.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true --run tools/redis-trace/TypedDemo.lean
make check CHECK_TARGETS='+Silmaril.Servers.Redis.Trace.Typed.Thms'
```
