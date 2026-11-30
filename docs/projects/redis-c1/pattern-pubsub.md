# Standalone pattern Pub/Sub

This experimental C1 profile extends the merged direct-channel model with
decoded `PSUBSCRIBE pattern [pattern ...]`, `PUNSUBSCRIBE [pattern ...]`, and
pattern deliveries from `PUBLISH`. The reference is Redis OSS 8.12.0 at commit
`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`. The profile uses a standalone primary,
a finite roster with fixed RESP2 or RESP3, unrestricted ACLs, enabled output, and
no resource or environmental dispatch gates. Requests have passed lookup and
arity checks. Channel and payload bytes may be arbitrary, including empty.
Matcher input lengths and the delivery count must fit Redis's C integer
parameters. [Direct profile](pubsub.md) · [Reference pin](reference.json) · [Coverage shard](pattern-pubsub-coverage.toml)

| Command or observation | Behavior in the profile |
| --- | --- |
| `PSUBSCRIBE` | One confirmation per argument in argument order. Each connection holds a set keyed by original pattern bytes. A duplicate confirms the same count. Distinct byte strings remain distinct even if they compile to the same matcher tokens. |
| Explicit `PUNSUBSCRIBE` | Remove each raw name and confirm in argument order, including missing and repeated names. Every byte string is admitted here because removing an unsupported name cannot affect the admitted registry. |
| No-argument `PUNSUBSCRIBE` | Remove all patterns in a permutation of the connection's pattern set. An empty set produces one null-pattern confirmation. Direct subscriptions remain active. |
| Subscription confirmation count | Every direct or pattern confirmation counts the issuer's distinct direct channels plus distinct raw patterns **after that argument**. For a no-argument removal, counts descend to the number of subscriptions of the other kind. The null confirmation carries that number too. |
| `PUBLISH` admission | RESP2 with either kind of active subscription gets the typed rejection and produces no deliveries. RESP3 can publish while subscribed. |
| `PUBLISH` notifications and integer | One `message` per direct recipient and one `pmessage` per matching (client, raw pattern) pair. A client with one direct subscription and two matching patterns contributes three to the integer. `pmessage` carries the original pattern, exact channel, and payload. |
| Protocol shapes | RESP2 emits typed arrays and RESP3 emits typed pushes for confirmations and notifications. The successful publisher's integer is a command reply. The typed null name corresponds to a RESP2 null bulk or RESP3 null. |

The loops, membership, and counts come from the pinned source. The mixed probe
covers the combined count even when the command changes only one kind of
subscription. [Argument loops and mode transitions][loops] · [Pattern membership][membership] · [Shapes and combined count][shapes] · [RESP2 gate][mode] · [Delivery loops][fanout] · [Integer reply][count]

## Byte-glob admission

The matcher follows the pinned `stringmatchlen` call with `nocase = 0` and
explicit byte lengths. `Glob.compile` admits literals, `?` for one byte,
`*`, adjacent stars, and backslash quoting of the next byte. Bracket classes
are nonempty and closed. They admit byte singletons, quoted singletons, an
initial `^` for negation, and inclusive ranges with ordinary ASCII endpoints
in either order. Inside a class, an unquoted `[`, `]`, `\`, `-`, or `^` is
reserved for grammar or requires quoting to be a singleton. Range endpoints
exclude those five bytes. Binary literals and singletons, including NUL and
high-bit bytes, retain exact byte equality. ASCII ranges agree with the C
comparison for either `char` signedness. [Matcher call site][fanout] · [Pinned matcher][matcher] · [Lean matcher][glob]

The implementation collapses adjacent stars and searches only nonempty
suffixes, with Redis's shared early-stop flag and its cutoff at recursive
nesting greater than 1000. The empty pattern matches the empty channel. On
entry, any nonempty pattern fails on an empty channel, including `*` and
`**`. Once a token consumes the final channel byte, trailing stars are
skipped, so `a**` matches `a`. The pinned fixtures cover these cases, reversed
ranges, escaped classes, case sensitivity, binary bytes, and the nesting
cutoff. [Pinned matcher][matcher] · [Runtime fixtures][probe]

The rows below illustrate the admission boundary. Every fixture succeeds
as a `PSUBSCRIBE` argument in the pinned server. The Lean decoder returns
`none` for these names, so a schedule with such a registration falls outside
the profile. The match column reports observed Linux amd64 behavior. [Runtime fixtures][probe] · [Lean checks][checks]

| Excluded syntax | Pattern bytes, using Python byte-literal notation | Channel bytes | Pinned match |
| --- | --- | --- | --- |
| Trailing backslash | `b"trailing\\"` | `b"trailing\\"` | yes |
| Unclosed class | `b"[ab"` | `b"a"` | yes |
| Escaped closing bracket with no class terminator | `b"[a\\]"` | `b"]"` | yes |
| Empty class | `b"[]"` | `b"a"` | no |
| Empty negated class | `b"[^]"` | `b"a"` | yes |
| Unquoted singleton hyphen | `b"[-ab]"` | `b"-"` | yes |
| Closing bracket used as a range endpoint | `b"[a-]"` | `b"_"` | yes |
| Unquoted caret after the class start | `b"[a^]"` | `b"^"` | yes |
| Unquoted opening bracket in a class | `b"[[]"` | `b"["` | yes |
| Backslash used as a range endpoint | `b"[a-\\z]"` | `b"_"` | yes |
| High-bit range endpoint | `b"[\x7f-\x81]"` | `b"A"` | yes |

## Enqueue order and theorems

For each publish occurrence the model admits a permutation of the distinct
matching raw patterns. Redis visits one server dictionary and sends each
pattern's deliveries before advancing to the next pattern. A single
per-publish witness captures that common order across clients. Each recipient
sees the subsequence for its own subscriptions and therefore sees the same
relative order for patterns shared with another recipient. The model leaves
dictionary layout and its effect on order between publish occurrences
abstract. Direct deliveries precede pattern deliveries on each connection.
The RESP3 self-publisher sees its integer first, due to the pending-push
queue. Commands and their per-connection outputs follow server execution order
in the identified schedule. No-argument `PUNSUBSCRIBE` has its own
permutation of the client's pattern dictionary. [Fan-out][fanout] · [Remove-all iterator][remove-all] · [Self-push deferral][defer] · [Flush][flush] · [Documented delivery order][concepts]

The observation relation is given by the outputs obtainable from the
permutation witnesses. The theorems identify membership and uniqueness per
pattern, give the exact ordered output shape and payload, and equate the
integer with the sum of the lengths of every connection's delivery list.
They isolate no-match, zero-delivery, and rejected cases and show that publish
preserves membership. Lifting a direct-only schedule with empty pattern
state preserves the entire original history, with each output embedded in
the new type, and the final registry. Projecting the ordinary session out
preserves the log and final registry, and running with it preserves the
session. [Definitions][defs] · [Theorems][thms]

The boundary is typed server-side enqueue. Wire encoding and negotiation,
ordinary and administrative command dispatch, sharded Pub/Sub, Cluster, other
publish sources, network delivery and faults, transactions, scripting, and
replication are outside the profile. The Lean proofs concern the model.
The source analysis and runtime probes pin the admitted matcher behavior and
command effects. Implementation refinement remains open.

## Reproduce

```sh
targets='+Silmaril.Servers.Redis.PubSub.Thms +Silmaril.Servers.Redis.PubSub.Checks +Silmaril.Servers.Redis.PubSub.Pattern.Thms +Silmaril.Servers.Redis.PubSub.Pattern.Checks'
lake build --wfail $targets
make check CHECK_TARGETS="$targets"
scripts/check-layout.sh
lake env lean -DautoImplicit=false -DwarningAsError=true tests/servers/redis-pattern-pubsub/Axioms.lean
python3 -I docs/projects/redis-c1/check_pubsub_coverage.py --profile pattern /path/to/redis-8.12.0
```

Run both probes against the pinned Linux amd64 image on a free port.

```sh
image=$(python3 -c 'import json; print(json.load(open("docs/projects/redis-c1/reference.json"))["runtime"]["image"])')
docker run --network host --platform linux/amd64 --rm --detach --name redis-c1-pattern-probe \
  "$image" redis-server --bind 127.0.0.1 --port 16388 --save '' --appendonly no
python3 -I tests/servers/redis-pattern-pubsub/probe.py
python3 -I tests/servers/redis-pubsub/probe.py --port 16388
docker stop redis-c1-pattern-probe
```

To rerun against pinned source, build the checkout with
`make MALLOC=libc OPTIMIZATION=-O1 BUILD_TLS=no SKIP_VEC_SETS=yes redis-server`,
start `src/redis-server` with the same arguments, and point both probes to
its port.

[matcher]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/util.c#L65-L200
[membership]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/pubsub.c#L593-L651
[remove-all]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/pubsub.c#L695-L713
[loops]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/pubsub.c#L790-L857
[shapes]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/pubsub.c#L266-L386
[fanout]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/pubsub.c#L718-L778
[count]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/pubsub.c#L868-L879
[mode]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L5043-L5060
[defer]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L562-L576
[flush]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L4617-L4621
[concepts]: https://github.com/redis/docs/blob/6a3fc1a8cfd79f58a63859f1823da66946b8b74f/content/develop/pubsub/_index.md#L29-L87
[glob]: ../../../Silmaril/Servers/Redis/PubSub/Pattern/Glob/Defs.lean
[defs]: ../../../Silmaril/Servers/Redis/PubSub/Pattern/Defs.lean
[thms]: ../../../Silmaril/Servers/Redis/PubSub/Pattern/Thms.lean
[checks]: ../../../Silmaril/Servers/Redis/PubSub/Pattern/Checks.lean
[probe]: ../../../tests/servers/redis-pattern-pubsub/probe.py
