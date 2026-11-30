# Workstream contracts

The shared interfaces are `Silmaril.Compiler.C.Flow.{Defs,Thms}`. Build
dialects independently against them; do not edit the original compact codec,
extractor, source origins or explorer manifests. Each dialect owns its
`Decl/Expr/State/Value/Stop` types and its `Flow.Semantics` value.

| Workstream | Module ownership and first interface | Prototype acceptance |
| --- | --- | --- |
| **C1: flow (this milestone)** | `Silmaril.Compiler.C.Flow.{Defs,Thms}`, `Silmaril.Compiler.C.Compact.Flow.{Defs,Thms,Examples}`, `Silmaril.Proofs.Compiler.C.{Flow,CompactFlow}`. | Checked declaration/body laws and conservative signed-int adapter; exact v1 artifact and proof bindings unchanged. |
| **C2: layout and pointers** | `Silmaril.Compiler.C.Compact.Layout.{Defs,Thms,Codec}`; proofs in `Silmaril.Proofs.Compiler.C.CompactLayout`. Start with `Layout.semantics : Flow.Semantics Layout.Decl Layout.Expr Layout.State Layout.Value Layout.Stop` under a fixed target ABI. The state relation must carry live object IDs, paths/offsets, bounds, and initialized byte or field observations. | One naturally aligned fixed struct with two integer fields, member read, `sizeof` of a complete type and `offsetof` of a named direct member; prove agreement with the existing layout operations under the ABI. For pointer addition, start with a fixed array, typed stride, signed index, and same live array provenance: one-past may be formed, never loaded. Prove a bounded address/field calculation lemma and check a source fixture through Ail/Core where supported. Refuse cross-object uses, dead objects, out-of-bounds or unaligned dereferences, pointer–integer round trips, bit-fields, flexible arrays, unions, packed layout, VLAs and observable block-scope cleanup. A flat address match alone is insufficient. |
| **C3: scalars and casts** | `Silmaril.Compiler.C.Compact.Scalar.{Defs,Thms,Codec}`; proofs in `Silmaril.Proofs.Compiler.C.CompactScalar`. Start with `Scalar.semantics : Flow.Semantics Scalar.Decl Scalar.Expr Scalar.State Scalar.Value Scalar.Stop`. Relate integer values by signedness, width and representability, not just by the underlying bit pattern. | One typed integer literal/cast chain with a conservative signed-int embedding lemma, including unsigned narrowing and a refused/explicitly profiled out-of-range signed conversion. Then try one binary32/binary64 literal and conversion with existing C3/IEEE machinery: state rounding mode, format, NaN and out-of-range behavior. If an exact bridge is missing, report that gap, not a rational-number substitute. For strings, begin with narrow decoded byte arrays plus terminator, immutable static object identity and in-bounds observation; defer pointer decay/sharing to integration or refuse it. Check positive and refused Ail/Core cases. |
| **C4: kinded holes** | Reserve `Silmaril.Compiler.C.Compact.Template.{Defs,Thms,Codec}`; proofs in `Silmaril.Proofs.Compiler.C.CompactTemplate`. No dependency from C2/C3. Start with distinct expression and statement IDs carrying expected type/context or a statement entry/exit contract. Supply a checked `instantiate : Template → Filling → Except Rejection (Flow.Body Decl Expr)` for **one** dialect first. | Show substitution respects lexical slot scopes (no accidental capture), repeated holes use the same filling, and expression vs statement fills are not interchangeable. Prove a concrete theorem quantified over **all** fillings satisfying local semantic contracts and all related entries, reusing sequence/branch laws. Include one typed expression fill and one statement fill, with negative kind and scope cases. Not C++ templates, deduction, or preprocessing. |

## Handoff and integration

1. Start C2 and C3 in parallel from C1. No common sum type, global type registry or
   layout/scalar cross-import is required. Use distinct module and fixture
   directories (`examples/compiles-to/compact-layout/` and
   `examples/compiles-to/compact-scalar/`). Keep parser coverage, capability
   rejection and runtime errors distinct.
2. Once both independently have a working model, choose shared value/storage
   representation at integration, not now. The first joint exercise is a
   typed read of a struct field followed by a scalar cast, with explicit
   intermediate value/state relations and a same-source Ail/Core check. If a
   capability cannot be combined without losing provenance, leave it refused.
3. Use a dialect-specific, versioned S-expression encoding and test exact
   roundtrips and malformed documents. Add a separate origin map for fresh
   occurrences. Bind exact bytes to Lean declarations before a viewer badge
   claims a proof; pretty text, formatting bytes and heap size are different
   measures. Integrate the explorer once per dialect, without inventing
   evidence or reusing C coordinates.
4. Per milestone: list supported and refused forms, specify the ABI and entry
   conditions, add a non-example semantic theorem and a small checked example,
   run warning-as-error builds and kernel replay. Treat Ail extraction,
   elaboration equality, generic agreement/refinement and concrete Core runs
   as different evidence. If a generic Core result is not feasible, name the
   missing state relation or simulation lemma precisely.
