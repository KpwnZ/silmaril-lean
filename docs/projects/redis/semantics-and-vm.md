# Outcome lattice, KV/fragment embeddings, completed histories, and VM status

This document reconciles the Redis semantic core checked on `main` (#5848, #5910) with the outcome-relation architecture from #5856. It covers:

1. **Checked atomic execution and the `Outcomes` (`QueryRel`) complete lattice.**
2. **Checked feature-fragment and legacy byte-KV embeddings** (and why feature union strictly exceeds pointwise join on mixed API sequences).
3. **Finite completed-history event well-formedness constraints** (`History.Valid`, `Invocation.Precedes`, `Linearization`, and `concurrent`).
4. **Scheduling-trace / choice-trace VM status** (explicitly marking PR #5861 as an **open candidate, not on `main`**).

---

## 1. Atomic execution and the `Outcomes` complete lattice (Checked on `main`, #5848)

In [`Silmaril/Servers/Redis/Defs.lean`](../../../Silmaril/Servers/Redis/Defs.lean), single-command execution is deterministic in the five-command no-expiry core (`step : Store → Command → Reply × Store`) and embeds into the server library's atomic relation via `atomic : State.Atomic Store Command Reply := State.Atomic.ofFun step`.

Identified schedules execute via `runSchedule` / `run`:

- `Observation := List (State.Op Command Reply) × Store` — the executed operations in server order (each carrying occurrence `id`, `req`, and `resp`) paired with the final store.
- `run := runSchedule step : Store → List (Nat × Command) → Observation`.

**Checked core execution theorems ([`Silmaril/Servers/Redis/Thms.lean`](../../../Silmaril/Servers/Redis/Thms.lean)):**

| Theorem | Exact statement |
| --- | --- |
| `error_preserves_store` | `step store command = (.error reason, next) → next = store` |
| `run_legal` | `State.Legal atomic store (run store schedule).1 (run store schedule).2` |
| `run_occurrences` | `(run store schedule).1.map (fun op => (op.id, op.req)) = schedule` |
| `run_append` | `run store (first ++ second) = let left := run store first; let right := run left.2 second; (left.1 ++ right.1, right.2)` |
| `concurrent_legal` | `concurrent store history outcome → State.Legal atomic store outcome.1 outcome.2` |
| `concurrent_occurrences` | `concurrent store history outcome → (outcome.1.map fun op => (op.id, op.req)).Perm (history.map fun request => (request.id, request.command))` |

### The `Outcomes` (`QueryRel`) complete lattice

Rather than inventing a Redis-only relation type, [`Silmaril/Servers/Redis/Defs.lean`](../../../Silmaril/Servers/Redis/Defs.lean) reuses [`Silmaril.Relational.QueryRel`](../../../Silmaril/Semantics/Relational/Query/Defs.lean) together with Mathlib's pointwise set-lattice order (`Mathlib.Data.Set.Lattice.Order`):

```lean
abbrev Outcomes (Input Result : Type) := QueryRel Store Input Result
```

Unfolded, `Outcomes Input Result` is the curried membership predicate `Store → Input → Result → Prop`, so every `(store, input)` pair maps to a set of admissible results:

- `sequential : Outcomes (List Command) Observation := QueryRel.ofTotal fun store commands => run store (commands.zipIdx.map fun (command, id) => (id, command))` — singleton outcome set at every `(store, commands)` using positional indices as occurrence IDs.
- `concurrent : Outcomes History Observation` — all `(log, finalStore)` observations realizable by a valid `Linearization` of `history`.
- `endings {Input : Type} (sem : Outcomes Input Observation) : Outcomes Input Store := sem.observe Prod.snd` — forgets the reply log and server order by taking the direct image on ending stores (`(Store × Input) → Set Store`).

**Checked lattice theorems ([`Silmaril/Servers/Redis/Thms.lean`](../../../Silmaril/Servers/Redis/Thms.lean)):**

| Theorem | Exact statement / meaning |
| --- | --- |
| `outcomes_le_iff` | `left ≤ right ↔ ∀ store input result, left store input result → right store input result` (pointwise inclusion / refinement) |
| `mem_inf` | `(left ⊓ right) store input result ↔ left store input result ∧ right store input result` (pointwise intersection) |
| `mem_sup` | `(left ⊔ right) store input result ↔ left store input result ∨ right store input result` (pointwise union) |
| `mem_top` | `(⊤ : Outcomes Input Result) store input result` (permits every outcome at every input) |
| `not_mem_bot` | `¬ (⊥ : Outcomes Input Result) store input result` (permits no outcomes — infeasible / empty relation) |
| `endings_mono` | `Monotone (endings (Input := Input))` (forgetting logs preserves inclusion) |

Because `⊥` refines every specification vacuously for safety (`⊥ ≤ spec`), non-vacuity / existence of runs is a separate obligation (`sequential` is total via `QueryRel.ofTotal`, while `concurrent` is inhabited only on `History.Valid` inputs with a consistent linearization). Note also that in the checked core, defined Redis execution errors (`.error .wrongType`) are ordinary `Reply` values rather than traps or undefined behavior; `WithUB` policy gating for unmodeled commands or memory policies remains **open scope** (see [`Silmaril.Semantics.Operational.Policy`](../../../Silmaril/Semantics/Operational/Policy/Defs.lean)).

---

## 2. Feature-fragment and legacy KV embeddings (Checked on `main`, #5848)

### Feature fragments and why API union strictly exceeds pointwise join

In [`Silmaril/Servers/Redis/Defs.lean`](../../../Silmaril/Servers/Redis/Defs.lean), command fragments are selected by `Features := Set CommandName`:

- `stringKV : Features := {name | name = .get ∨ name = .set ∨ name = .del}`
- `lists : Features := {name | name = .lpush ∨ name = .lpop}`
- `restrict allowed sem := fun store input result => allowed input ∧ sem store input result` (disallowed inputs yield the empty outcome set).
- `sequentialFragment (features : Features) := restrict (fun commands => ∀ command ∈ commands, command.name ∈ features) sequential`
- `concurrentFragment (features : Features) := restrict (fun history => ∀ request ∈ history, request.command.name ∈ features) concurrent`

**Checked fragment theorems ([`Silmaril/Servers/Redis/Thms.lean`](../../../Silmaril/Servers/Redis/Thms.lean)):**

| Theorem | Exact statement |
| --- | --- |
| `restrict_mono` | `(∀ i, small i → large i) → restrict small sem ≤ restrict large sem` |
| `sequentialFragment_mono` | `Monotone sequentialFragment` |
| `concurrentFragment_mono` | `Monotone concurrentFragment` |
| `sequentialFragment_inf` | `sequentialFragment (first ∩ second) = sequentialFragment first ⊓ sequentialFragment second` |
| `sequentialFragment_sup_le` | `sequentialFragment first ⊔ sequentialFragment second ≤ sequentialFragment (first ∪ second)` |

**Why the inclusion `sequentialFragment_sup_le` is strict (checked witness in [`Checks.lean`](../../../Silmaril/Servers/Redis/Checks.lean)):**

The relational join `sequentialFragment stringKV ⊔ sequentialFragment lists` takes the pointwise union of admissible outcomes at each input sequence `cmds`. Therefore a sequence `cmds` has an outcome in the join **only if** all commands in `cmds` belong to `stringKV`, **or** all commands in `cmds` belong to `lists`. By contrast, `sequentialFragment (stringKV ∪ lists)` admits **mixed** sequences combining both families over the shared keyspace.

[`Silmaril/Servers/Redis/Checks.lean`](../../../Silmaril/Servers/Redis/Checks.lean) checks this separation directly on:

- `mixed : List Command := [.set key payload, .lpush [] key []]` (where `key := [0, 255]`, `payload := [13, 10, 255, 0]`)
- `mixedResult : Observation := run Store.empty [(0, .set key payload), (1, .lpush [] key [])]`

proving:
```lean
sequentialFragment (stringKV ∪ lists) Store.empty mixed mixedResult ∧
  ¬ (sequentialFragment stringKV ⊔ sequentialFragment lists) Store.empty mixed mixedResult
```

More generally, when extending the core to additional command families (expiry, sets, hashes, transactions), cross-command invariants (`WRONGTYPE` rejection, empty-container auto-deletion, shared-key overwrites, expiry clearing on `SET`) require reasoning over the combined shared-store semantics—not merely taking the pointwise join of isolated per-family relations.

### Legacy / abstract byte KV embedding (`Silmaril.Servers.Redis.Kv`, #5848)

[`Silmaril/Servers/Redis/Kv/Defs.lean`](../../../Silmaril/Servers/Redis/Kv/Defs.lean) defines a minimal single-key binary-valued KV model and embeds it into Redis:

- **Abstract KV types:** `Kv.Store := Key → Option Bytes`, `Kv.Operation` (`read key | put key value | remove key`), `Kv.Reply` (`found (Option Bytes) | written | removed (existed : Bool)`), `Kv.step`, and `Kv.run := runSchedule Kv.step`.
- **Embeddings into Redis:**
  - `Kv.embed (store : Kv.Store) : Redis.Store := fun key => (store key).map Value.string` (maps a string-only store into Redis's tagged store).
  - `Kv.Operation.command`: `.read key ↦ .get key`, `.put key value ↦ .set key value`, `.remove key ↦ .del key []` (singleton `DEL`).
  - `Kv.Reply.encode`: `.found none ↦ .null`, `.found (some v) ↦ .bulk v`, `.written ↦ .ok`, `.removed existed ↦ .integer (if existed then 1 else 0)`.
  - `Kv.encodeObservation`: maps each `State.Op` through `Operation.command` and `Reply.encode`, and embeds the final store via `Kv.embed`.

**Checked KV embedding theorems ([`Silmaril/Servers/Redis/Kv/Thms.lean`](../../../Silmaril/Servers/Redis/Kv/Thms.lean)):**

| Theorem | Exact statement |
| --- | --- |
| `Kv.step_agrees` | `Redis.step (embed store) operation.command = let result := step store operation; (result.1.encode, embed result.2)` |
| `Kv.run_agrees` | `Redis.run (embed store) (schedule.map fun (id, operation) => (id, operation.command)) = encodeObservation (run store schedule)` |

**Scope boundary of the legacy KV embedding:**
1. The initial Redis store must be string-only (`Kv.embed store`), so no `WRONGTYPE` errors arise on `read`/`put`/`remove`.
2. `Kv.Operation.remove` translates only to **singleton** `.del key []`. Redis's variadic multi-key `DEL key more` belongs to `stringKV` (`CommandName.del`), but its atomic multi-key removal is **outside** this single-key KV correspondence.

---

## 3. Finite completed-history event well-formedness constraints (Checked on `main`, #5848 & #5910)

In [`Silmaril/Servers/Redis/Defs.lean`](../../../Silmaril/Servers/Redis/Defs.lean) and [`Silmaril/Servers/Redis/History/Defs.lean`](../../../Silmaril/Servers/Redis/History/Defs.lean), concurrent inputs are finite lists of completed client invocations:

```lean
structure Invocation where
  id : Nat
  client : Nat
  command : Command
  invoked : Nat
  returned : Nat

abbrev History := List Invocation
```

Note that `Invocation` records **event positions** (`invoked`, `returned`) in a common global event timeline, **not** reply values; reply values are produced by execution (`Observation`) and compared against recorded replies via `MatchesReplies reply outcome.1` when checking an external log. The list order of `history : History` is arbitrary.

### The three well-formedness constraints (`History.Valid`)

```lean
def History.Valid (history : History) : Prop :=
  (history.map Invocation.id).Nodup ∧
  (history.flatMap fun request => [request.invoked, request.returned]).Nodup ∧
  ∀ request ∈ history, request.invoked < request.returned
```

Every valid completed history must satisfy all three constraints:

1. **Globally unique occurrence IDs:** `(history.map Invocation.id).Nodup`. Each command invocation carries a distinct `id : Nat`, enabling unambiguous matching between input invocations, log entries (`State.Op.id`), recorded reply functions `reply : Nat → Reply`, and projected server/object-store events.
2. **Globally unique event positions:** `(history.flatMap fun request => [request.invoked, request.returned]).Nodup`. Every invocation timestamp and every return timestamp across the entire history is distinct—no two events share a position, establishing a strict total order on endpoints (and allowing `History.timeline` to sort endpoints unambiguously in `Institution/Defs.lean`).
3. **Completed positive-duration intervals:** `∀ request ∈ history, request.invoked < request.returned`. Every entry in `history` has already returned, strictly after its own invocation.

### Precedence, real-time linearizations, and SC orders

- **Per-client program order ([`History/Defs.lean`](../../../Silmaril/Servers/Redis/History/Defs.lean)):**
  ```lean
  def Invocation.ClientBefore (first second : Invocation) : Prop :=
    first.client = second.client ∧ first.invoked < second.invoked
  ```
  Orders invocations issued by the same client by their invocation position, **including when that client pipelines calls** (so `second` may be invoked before `first` returns, yet `first.ClientBefore second` still forces `first` ahead of `second`).
- **Real-time + client precedence ([`Defs.lean`](../../../Silmaril/Servers/Redis/Defs.lean)):**
  ```lean
  def Invocation.Precedes (earlier later : Invocation) : Prop :=
    earlier.returned < later.invoked ∨
    earlier.client = later.client ∧ earlier.invoked < later.invoked
  ```
  Requires `earlier` before `later` whenever `earlier` completed before `later` started **or** both belong to the same client with `earlier` invoked first.
- **Admissible schedules:**
  - `Linearization history order : Prop := history.Valid ∧ order.Perm history ∧ order.Pairwise (fun first second => ¬ second.Precedes first)`
  - `SCOrder history order : Prop := history.Valid ∧ order.Perm history ∧ order.Pairwise (fun first second => ¬ second.ClientBefore first)`

### Checked overlapping, nonoverlapping, and pipelined examples ([`Checks.lean`](../../../Silmaril/Servers/Redis/Checks.lean))

Start from `Store.empty`, with `writing := ⟨id := 0, client := 0, command := .set key payload, invoked := 0, returned := 2⟩` and `deleting := ⟨id := 1, client := 1, command := .del key [], invoked := 1, returned := 3⟩`:

1. **Overlapping distinct clients (`[writing, deleting]`):** Both `[writing, deleting]` (replies `[.ok, .integer 1]`, key absent) and `[deleting, writing]` (replies `[.integer 0, .ok]`, key holds `payload`) are checked in `concurrent Store.empty [writing, deleting]`.
2. **Nonoverlapping distinct clients (`later := { deleting with invoked := 3, returned := 4 }`):** `writing.returned = 2 < 3 = later.invoked`, so `¬ Linearization [writing, later] [later, writing]` is checked.
3. **Pipelined same client (`pipelined := { deleting with client := writing.client }`):** Even though the intervals `[0, 2]` and `[1, 3]` still overlap, `writing.client = pipelined.client` and `0 < 1`, so `¬ Linearization [writing, pipelined] [pipelined, writing]` is checked.

### Explicit exclusions of the finite completed-history model

As documented in [`docs/projects/redis.md`](../redis.md) and [`History/Defs.lean`](../../../Silmaril/Servers/Redis/History/Defs.lean), this model covers **finite, completed histories** only. Pending (unreturned) calls, client disconnects, TCP stream delivery order, and infinite runs are outside `Redis.History` (note that `Silmaril.Servers.ObjectStore.History` and `Silmaril.Servers.State.Hist` do permit pending calls, which is why the fixed-key bridge in #5902 projects *completed* Redis executions into the strong object model).

---

## 4. Choice-trace / scheduling-trace VM status

### PR #5861 — Open candidate, **not on `main`**

> **Status check:** PR **#5861** (*"Replay Redis concurrent outcomes from scheduling traces"*, branch `codex/redis-c3-trace-vm`) is currently **OPEN and not merged on `main`** (CI not yet green/merged). Accordingly, **no `Silmaril.Servers.Redis.Trace.*` modules, VM theorems, or `tools/redis-trace/Demo.lean` commands exist on `main`** and none are claimed as checked here.

When #5861 (or a successor) is merged and green on `main`, this section should be updated with the exact merged module paths, theorem statements, and executable replay commands.

### Design principles retained for future nondeterministic VMs (Open scope / Planned)

The original C4 design (#5856) identified why an executable reference VM for later nondeterministic Redis commands (`SPOP`, `RANDOMKEY`, permutation-invariant `SMEMBERS`/`HKEYS`, monotonic clock ticks for `TTL`/`EXPIRE`) should take explicit finite **choice witnesses** rather than enumerating all successors (as in [`Silmaril.Semantics.Operational.Execution`](../../../Silmaril/Semantics/Operational/Execution.lean) `Enumerator`):

1. **Unbounded or factorial branching:** Clock ticks (`Nat`), arbitrary keys (`Bytes`), and set permutations (`n!`) cannot be enumerated inside a kernel-friendly evaluator.
2. **Soundness + existential completeness without enumeration:** Given a finite trace of commands and choice witnesses (or scheduling indices, as explored in open candidate #5861), a validator checks each witness decidably against the current state (`none` rejects an inadmissible witness without implying UB), giving soundness (`runVM → RelSteps`) and existential completeness (`RelSteps → ∃ trace, runVM`) by induction on the relational derivation.
3. **Material limits:** Existential completeness covers finite traces only (`May`, not `Must` without determinism or universal quantification), and rejecting an invalid witness (`none`) is distinct from undefined behavior.
