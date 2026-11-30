# Experimental binary string wire histories

`WireHistory.Strings` extends the completed, unbatched WireHistory profile with
all 19 forms of the binary string grammar. The original list, hash (including
counted hash), and set router keeps priority for recognized names and supplies
its original diagnostics. An unsupported name goes to `StringArgv.decode`.
`names_disjoint` proves that every string name reaches that decoder, and
`decode_string` preserves its exact result. Plain SET, GETRANGE, and other
forms outside the linked string grammar remain outside this wire profile.
[Original wire router](https://github.com/hiloopai/silmaril-lean/pull/6205) ·
[Binary string grammar and its 19 forms](string-argv-coverage.toml) ·
[Typed string handler](https://github.com/hiloopai/silmaril-lean/pull/6025)

The log reader uses the same inline and multibulk framing, one admitted frame
per slot, one log per client, and strictly increasing invocation positions
within each log. `decodeLog_iff` preserves the original occurrence IDs, client
IDs, and event positions and requires the byte log to end at a frame boundary.
The scheduler validates global event and occurrence metadata and preserves
per-client program order. Its event positions supply no cross-client real-time
constraint. The original unbatched profile still builds against the shared
reader. [Completed-history profile](wire-admissible-histories.md) ·
[Bridge theorems](../../../../Silmaril/Servers/Redis/WireHistory/Strings/Thms.lean)

For each scheduler choice list, `wireReplay_iff` equates the full identified
operation log, concrete replies and entire final store with typed replay.
`wireOutcomes_iff` equates the outcomes over all choice lists with the admissible
typed outcomes. The typed dispatch uses the graph of `Data.Strings.step` on the
same store as the original handlers. Hash enumeration order and set sampling
stay relational, including the set successor store determined by a pop.
A handler error is a concrete reply. An argv rejection prevents formation of a
clean completed history. [Definitions](../../../../Silmaril/Servers/Redis/WireHistory/Strings/Defs.lean)

## Checked pipelines

Client A uses multibulk frames to push onto a binary key, receive WRONGTYPE from
GETDEL, overwrite the list with SET XX, receive WRONGTYPE from LLEN, and read
the new string with GETEX. The key contains NUL and a non-UTF-8 byte. Its value
also contains CRLF. The same pipeline continues with inline HSET, HGETALL, and
RPUSH. Client B adds two set members and pops one. Lean checks both hash reply
orders independently of both samples, with a different entire final store for
each popped member. A second pipeline demonstrates the clean-log boundary:
malformed INCR prevents admission even though the following LLEN frame is valid.
[Kernel checks](../../../../Silmaril/Servers/Redis/WireHistory/Strings/Checks.lean)

The differential probe reads the exact pipeline bytes, occurrence IDs, and
permitted observations from Lean. The Redis 8.12.0 container runs one serial
ordering of those pipelines. The probe compares the ordered RESP2 replies,
all four fixture keys and the total key count, and checks that Redis returns an
arity error followed by the LLEN reply for the malformed pipeline.
[Probe](../../../../tests/servers/redis-data/check_wire_string_history.py) ·
[Pinned image](../reference.json) · [Evidence shard](wire-string-histories.toml)

Clean EXEC is outside this extension. Its decoded queue and singleton actions
use the original request type, which also fixes the FIFO log and queued
occurrence proofs. Admitting this sum there would require generalizing those
interfaces. This is a Lean model agreement result for finite unbatched logs.
Expiry, dirty queues, and network timing are outside the profile. The pinned
probe covers concrete cases. [Clean framed EXEC](https://github.com/hiloopai/silmaril-lean/pull/6226)

```sh
lake build --wfail +Silmaril.Servers.Redis.WireHistory.Strings.Checks +Silmaril.Servers.Redis.WireHistory.Checks +Silmaril.Servers.Redis.WireExec.Checks +Silmaril.Servers.Redis.StringArgv.Checks
make check CHECK_TARGETS='+Silmaril.Servers.Redis.WireHistory.Strings.Checks +Silmaril.Servers.Redis.WireHistory.Checks +Silmaril.Servers.Redis.WireExec.Checks +Silmaril.Servers.Redis.StringArgv.Checks'
lake env lean -DautoImplicit=false -DwarningAsError=true tests/servers/redis-data/WireStringHistoryAxioms.lean
python3 -B tests/servers/redis-data/check_wire_string_history.py
```
