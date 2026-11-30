module

public import Silmaril.Servers.Redis.PubSub.Pattern.Defs
import Silmaril.Proofs.Servers.Redis.PubSub.Pattern.Basic

public section

namespace Silmaril.Servers.Redis.PubSub.Pattern

variable {clients : Nat} {Data : Type}

/-- A recipient gets a pattern notification exactly when it holds that raw pattern
and the pattern matches the channel. -/
theorem mem_patternsFor (registry : Registry clients) (channel : Bytes)
    {order : List Glob.Name} (permutation : order.Perm (registry.matchingPatterns channel))
    (client : Fin clients) (name : Glob.Name) :
    name ∈ patternsFor registry order client ↔
      name ∈ (registry.patterns client).val ∧ name.matches channel = true :=
  Proofs.Servers.Redis.PubSub.Pattern.mem_patternsFor registry channel permutation client name

/-- Each raw matching subscription occurs once per recipient. -/
theorem patternsFor_nodup (registry : Registry clients) (channel : Bytes)
    {order : List Glob.Name} (permutation : order.Perm (registry.matchingPatterns channel))
    (client : Fin clients) :
    (patternsFor registry order client).Nodup :=
  Proofs.Servers.Redis.PubSub.Pattern.patternsFor_nodup registry channel permutation client

/-- The publisher's integer comes first on its own connection. Each recipient's
direct message precedes its pattern messages. Pattern messages follow the
same order witness, filtered to that recipient's subscriptions. -/
theorem publish_output (registry : Registry clients) {req : Request clients}
    {channel payload : Bytes} (command : req.command = .direct (.publish channel payload))
    (allowed : registry.canPublish req.client = true) (client : Fin clients) :
    (stepRegistry registry req).1 client =
      (if client = req.client then [.direct (.integer (deliveryCount registry channel))] else []) ++
      (if registry.direct.subscribed client channel then
        [.direct ((registry.direct client).protocol.wrap (.message channel payload))] else []) ++
      ((patternsFor registry (req.publishOrder registry channel).val client).map fun name =>
        wrap (registry.direct client).protocol (.pmessage name.val channel payload)) :=
  Proofs.Servers.Redis.PubSub.Pattern.publish_output registry command allowed client

/-- Each direct or pattern notification contributes one delivery, with the exact
channel and payload and, for a pattern notification, the original pattern bytes. -/
theorem publish_deliveries (registry : Registry clients) {req : Request clients}
    {channel payload : Bytes} (command : req.command = .direct (.publish channel payload))
    (allowed : registry.canPublish req.client = true) (client : Fin clients) :
    ((stepRegistry registry req).1 client).filterMap Output.delivery? =
      (if registry.direct.subscribed client channel then [.message channel payload] else []) ++
      ((patternsFor registry (req.publishOrder registry channel).val client).map fun name =>
        .pmessage name.val channel payload) :=
  Proofs.Servers.Redis.PubSub.Pattern.publish_deliveries registry command allowed client

/-- The admitted publisher's integer counts all notifications in the per-client
outputs, including every matching pattern and any direct message to the same client. -/
theorem publish_count (registry : Registry clients) {req : Request clients}
    {channel payload : Bytes} (command : req.command = .direct (.publish channel payload))
    (allowed : registry.canPublish req.client = true) :
    let output := (stepRegistry registry req).1
    (output req.client).head? = some (.direct (.integer
      ((List.finRange clients).map fun client => ((output client).filterMap Output.delivery?).length).sum)) :=
  Proofs.Servers.Redis.PubSub.Pattern.publish_count registry command allowed

/-- With no matching subscription at a given client, its only possible delivery
is its direct message. -/
theorem publish_no_pattern (registry : Registry clients) {req : Request clients}
    {channel payload : Bytes} (command : req.command = .direct (.publish channel payload))
    (allowed : registry.canPublish req.client = true) (client : Fin clients)
    (noPattern : ∀ name ∈ (registry.patterns client).val, name.matches channel = false) :
    ((stepRegistry registry req).1 client).filterMap Output.delivery? =
      if registry.direct.subscribed client channel then [.message channel payload] else [] :=
  Proofs.Servers.Redis.PubSub.Pattern.publish_no_pattern registry command allowed client noPattern

/-- With no direct subscriber and no matching pattern, the integer zero is the
publisher's only output and all other connections see no output. -/
theorem publish_zero (registry : Registry clients) {req : Request clients}
    {channel payload : Bytes} (command : req.command = .direct (.publish channel payload))
    (allowed : registry.canPublish req.client = true)
    (noDirect : ∀ client, registry.direct.subscribed client channel = false)
    (noPattern : ∀ client, ∀ name ∈ (registry.patterns client).val, name.matches channel = false)
    (client : Fin clients) :
    (stepRegistry registry req).1 client =
      if client = req.client then [.direct (.integer 0)] else [] :=
  Proofs.Servers.Redis.PubSub.Pattern.publish_zero registry command allowed noDirect noPattern client

/-- A rejected publish emits only the issuer's typed rejection. -/
theorem publish_rejected (registry : Registry clients) {req : Request clients}
    {channel payload : Bytes} (command : req.command = .direct (.publish channel payload))
    (forbidden : registry.canPublish req.client = false) (client : Fin clients) :
    (stepRegistry registry req).1 client =
      if client = req.client then [.direct .publishForbidden] else [] :=
  Proofs.Servers.Redis.PubSub.Pattern.publish_rejected registry command forbidden client

/-- Publishing leaves both registries unchanged, regardless of admission. -/
theorem publish_preserves_registry (registry : Registry clients) {req : Request clients}
    {channel payload : Bytes} (command : req.command = .direct (.publish channel payload)) :
    (stepRegistry registry req).2 = registry :=
  Proofs.Servers.Redis.PubSub.Pattern.publish_preserves_registry registry command

/-- With empty pattern state, the original direct transition and all of its
output order are preserved through the embedding. -/
theorem step_ofDirect (direct : PubSub.Registry clients) (req : PubSub.Request clients) :
    stepRegistry (Registry.ofDirect direct) (Request.ofDirect req) =
      let (output, final) := PubSub.stepRegistry direct req
      (Observation.ofDirect output, Registry.ofDirect final) :=
  Proofs.Servers.Redis.PubSub.Pattern.step_ofDirect direct req

/-- Embedding a direct-only schedule preserves every observed operation, its
occurrence ID, per-connection output order, and the final direct registry. -/
theorem run_ofDirect (direct : PubSub.Registry clients)
    (schedule : List (Nat × PubSub.Request clients)) :
    runRegistry (Registry.ofDirect direct) (schedule.map fun (id, req) => (id, Request.ofDirect req)) =
      let (log, final) := PubSub.runRegistry direct schedule
      (log.map liftOccurrence, Registry.ofDirect final) :=
  Proofs.Servers.Redis.PubSub.Pattern.run_ofDirect direct schedule

/-- Erasing the ordinary session preserves the Pub/Sub log and final registry.
The full run also preserves the session. -/
theorem run_projection (server : Server Data clients) (schedule : List (Nat × Request clients)) :
    run server schedule =
      let (log, registry) := runRegistry server.registry schedule
      (log, { server with registry }) :=
  Proofs.Servers.Redis.PubSub.Pattern.run_projection server schedule

end Silmaril.Servers.Redis.PubSub.Pattern
