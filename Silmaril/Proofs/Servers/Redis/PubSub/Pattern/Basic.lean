module

public import Silmaril.Servers.Redis.PubSub.Pattern.Defs
import Mathlib.Data.List.Dedup

public section

namespace Silmaril.Proofs.Servers.Redis.PubSub.Pattern

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.PubSub.Pattern
open Silmaril.Servers.Redis.PubSub.Pattern.Internal

variable {clients : Nat} {Data : Type}

private theorem mem_matchingPatterns (registry : Registry clients) (channel : Bytes)
    (name : Glob.Name) :
    name ∈ registry.matchingPatterns channel ↔
      (∃ client, name ∈ (registry.patterns client).val) ∧ name.matches channel = true := by
  simp [Registry.matchingPatterns, List.mem_dedup, List.mem_finRange]

theorem mem_patternsFor (registry : Registry clients) (channel : Bytes)
    {order : List Glob.Name} (permutation : order.Perm (registry.matchingPatterns channel))
    (client : Fin clients) (name : Glob.Name) :
    name ∈ patternsFor registry order client ↔
      name ∈ (registry.patterns client).val ∧ name.matches channel = true := by
  simp only [patternsFor, List.mem_filter, List.contains_iff_mem, permutation.mem_iff,
    mem_matchingPatterns]
  constructor
  · rintro ⟨⟨_, matched⟩, member⟩
    exact ⟨member, matched⟩
  · rintro ⟨member, matched⟩
    exact ⟨⟨⟨client, member⟩, matched⟩, member⟩

theorem patternsFor_nodup (registry : Registry clients) (channel : Bytes)
    {order : List Glob.Name} (permutation : order.Perm (registry.matchingPatterns channel))
    (client : Fin clients) :
    (patternsFor registry order client).Nodup := by
  have distinct : (registry.matchingPatterns channel).Nodup := (List.nodup_dedup _).filter _
  exact (permutation.nodup_iff.mpr distinct).filter _

theorem publish_output (registry : Registry clients) {req : Request clients}
    {channel payload : Bytes} (command : req.command = .direct (.publish channel payload))
    (allowed : registry.canPublish req.client = true) (client : Fin clients) :
    (stepRegistry registry req).1 client =
      (if client = req.client then [.direct (.integer (deliveryCount registry channel))] else []) ++
      (if registry.direct.subscribed client channel then
        [.direct ((registry.direct client).protocol.wrap (.message channel payload))] else []) ++
      ((patternsFor registry (req.publishOrder registry channel).val client).map fun name =>
        wrap (registry.direct client).protocol (.pmessage name.val channel payload)) := by
  simp [stepRegistry, command, allowed, directMessages, patternMessages]

private theorem direct_delivery (protocol : PubSub.Protocol) (channel payload : Bytes) :
    (Output.direct (protocol.wrap (.message channel payload))).delivery? =
      some (.message channel payload) := by
  cases protocol <;> rfl

private theorem pattern_delivery (protocol : PubSub.Protocol) (pattern channel payload : Bytes) :
    (wrap protocol (.pmessage pattern channel payload)).delivery? =
      some (.pmessage pattern channel payload) := by
  cases protocol <;> rfl

theorem publish_deliveries (registry : Registry clients) {req : Request clients}
    {channel payload : Bytes} (command : req.command = .direct (.publish channel payload))
    (allowed : registry.canPublish req.client = true) (client : Fin clients) :
    ((stepRegistry registry req).1 client).filterMap Output.delivery? =
      (if registry.direct.subscribed client channel then [.message channel payload] else []) ++
      ((patternsFor registry (req.publishOrder registry channel).val client).map fun name =>
        .pmessage name.val channel payload) := by
  rw [publish_output registry command allowed]
  simp only [List.filterMap_append, List.filterMap_map, Function.comp_def, pattern_delivery,
    List.filterMap_eq_map']
  have reply :
      (if client = req.client then [.direct (.integer (deliveryCount registry channel))] else
        []).filterMap Output.delivery? = [] := by
    split <;> rfl
  have direct :
      (if registry.direct.subscribed client channel then
        [.direct ((registry.direct client).protocol.wrap (.message channel payload))] else
        []).filterMap Output.delivery? =
        if registry.direct.subscribed client channel then [.message channel payload] else [] := by
    split <;> simp [direct_delivery]
  rw [reply, direct, List.nil_append]

private theorem sum_counts {α : Type} (values : List α) (test : α → Bool) (count : α → Nat) :
    (values.map (fun x => (if test x then 1 else 0) + count x)).sum =
      (values.filter test).length + (values.map count).sum := by
  induction values with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
    cases test x <;> simp <;> omega

theorem publish_count (registry : Registry clients) {req : Request clients}
    {channel payload : Bytes} (command : req.command = .direct (.publish channel payload))
    (allowed : registry.canPublish req.client = true) :
    let output := (stepRegistry registry req).1
    (output req.client).head? = some (.direct (.integer
      ((List.finRange clients).map fun client => ((output client).filterMap Output.delivery?).length).sum)) := by
  have count_eq (client : Fin clients) :
      (((stepRegistry registry req).1 client).filterMap Output.delivery?).length =
        (if registry.direct.subscribed client channel then 1 else 0) +
          (patternsFor registry (registry.matchingPatterns channel) client).length := by
    have perm := ((req.publishOrder registry channel).property.filter
      fun name => (registry.patterns client).val.contains name).length_eq
    change (patternsFor registry (req.publishOrder registry channel).val client).length =
      (patternsFor registry (registry.matchingPatterns channel) client).length at perm
    rw [publish_deliveries registry command allowed, List.length_append, List.length_map, perm]
    cases registry.direct.subscribed client channel <;> rfl
  simp only [count_eq, sum_counts]
  simp [publish_output registry command allowed, deliveryCount, PubSub.Registry.recipients]

private theorem patternsFor_empty (registry : Registry clients) (channel : Bytes)
    {order : List Glob.Name} (permutation : order.Perm (registry.matchingPatterns channel))
    (client : Fin clients)
    (noPattern : ∀ name ∈ (registry.patterns client).val, name.matches channel = false) :
    patternsFor registry order client = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro name member
  obtain ⟨registered, matched⟩ := (mem_patternsFor registry channel permutation client name).mp member
  simp [noPattern name registered] at matched

theorem publish_no_pattern (registry : Registry clients) {req : Request clients}
    {channel payload : Bytes} (command : req.command = .direct (.publish channel payload))
    (allowed : registry.canPublish req.client = true) (client : Fin clients)
    (noPattern : ∀ name ∈ (registry.patterns client).val, name.matches channel = false) :
    ((stepRegistry registry req).1 client).filterMap Output.delivery? =
      if registry.direct.subscribed client channel then [.message channel payload] else [] := by
  have empty := patternsFor_empty registry channel (req.publishOrder registry channel).property client
    noPattern
  simp [publish_deliveries registry command allowed, empty]

theorem publish_zero (registry : Registry clients) {req : Request clients}
    {channel payload : Bytes} (command : req.command = .direct (.publish channel payload))
    (allowed : registry.canPublish req.client = true)
    (noDirect : ∀ client, registry.direct.subscribed client channel = false)
    (noPattern : ∀ client, ∀ name ∈ (registry.patterns client).val, name.matches channel = false)
    (client : Fin clients) :
    (stepRegistry registry req).1 client =
      if client = req.client then [.direct (.integer 0)] else [] := by
  have canonical (client : Fin clients) :=
    patternsFor_empty registry channel (.refl _) client (noPattern client)
  have actual := patternsFor_empty registry channel (req.publishOrder registry channel).property client
    (noPattern client)
  have count : deliveryCount registry channel = 0 := by
    simp [deliveryCount, PubSub.Registry.recipients, noDirect, canonical]
  simp [publish_output registry command allowed, noDirect, actual, count]

theorem publish_rejected (registry : Registry clients) {req : Request clients}
    {channel payload : Bytes} (command : req.command = .direct (.publish channel payload))
    (forbidden : registry.canPublish req.client = false) (client : Fin clients) :
    (stepRegistry registry req).1 client =
      if client = req.client then [.direct .publishForbidden] else [] := by
  simp [stepRegistry, command, forbidden]

theorem publish_preserves_registry (registry : Registry clients) {req : Request clients}
    {channel payload : Bytes} (command : req.command = .direct (.publish channel payload)) :
    (stepRegistry registry req).2 = registry := by
  cases allowed : registry.canPublish req.client <;> simp [stepRegistry, command, allowed]

private theorem directWithCount_zero : directWithCount 0 = Output.direct := by
  funext output
  cases output with
  | array event | push event =>
    cases event with
    | confirmation ack => cases ack <;> simp [directWithCount]
    | message => rfl
  | integer | publishForbidden => rfl

theorem step_ofDirect (direct : PubSub.Registry clients) (req : PubSub.Request clients) :
    stepRegistry (Registry.ofDirect direct) (Request.ofDirect req) =
      let (output, final) := PubSub.stepRegistry direct req
      (Observation.ofDirect output, Registry.ofDirect final) := by
  cases req with
  | mk actor cmd unsubscribeOrder =>
    cases cmd with
    | subscribe first rest | unsubscribe rest =>
      simp only [stepRegistry, Request.ofDirect, stepDirectSubscriptions, Registry.ofDirect,
        Names.empty, List.length_nil]
      congr 1
      funext client
      simp only [Observation.ofDirect, directWithCount_zero]
    | publish channel payload =>
      cases allowed : direct.canPublish actor <;>
        simp [stepRegistry, Request.ofDirect, PubSub.stepRegistry, Registry.canPublish, allowed,
          Registry.ofDirect, Names.empty, directMessages, deliveryCount, patternsFor,
          patternMessages] <;>
        funext client <;>
        by_cases actorEq : client = actor <;>
        by_cases hit : direct.subscribed client channel = true <;>
        simp_all only [Observation.ofDirect, ite_true, ite_false, Bool.false_eq_true,
          List.map_nil, List.map_cons, List.nil_append, List.cons_append]

theorem run_ofDirect (direct : PubSub.Registry clients)
    (schedule : List (Nat × PubSub.Request clients)) :
    runRegistry (Registry.ofDirect direct) (schedule.map fun (id, req) => (id, Request.ofDirect req)) =
      let (log, final) := PubSub.runRegistry direct schedule
      (log.map liftOccurrence, Registry.ofDirect final) := by
  induction schedule generalizing direct with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨id, req⟩ := item
    simp only [List.map_cons, runSchedule, step_ofDirect, ih, liftOccurrence]

theorem run_projection (server : Server Data clients) (schedule : List (Nat × Request clients)) :
    run server schedule =
      let (log, registry) := runRegistry server.registry schedule
      (log, { server with registry }) := by
  induction schedule generalizing server with
  | nil => cases server; rfl
  | cons item rest ih =>
    obtain ⟨id, req⟩ := item
    simp only [runSchedule, PubSub.Pattern.step, ih]

end Silmaril.Proofs.Servers.Redis.PubSub.Pattern
