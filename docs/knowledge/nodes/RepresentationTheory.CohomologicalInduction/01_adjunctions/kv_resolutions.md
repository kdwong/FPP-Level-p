---
id: classical_fpp.kv_resolutions
title: Injective and projective resolutions
kind: theorem
status: proved
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.kv_adjoints
source:
  spans:
  - artifact: classical-fpp-70
    locator: §2.2, p. 4, Theorem 2.3
lean:
  repository: fpp
  modules:
  - SharedGK.Resolutions.Injectives
  - SharedGK.Resolutions.Projectives
  declarations:
  - Langlands.HarishChandra.GK.cofree_injective
  - Langlands.HarishChandra.GK.instEnoughInjectives
  - Langlands.HarishChandra.GK.instEnoughProjectives
  - Langlands.HarishChandra.GK.injectiveResolution
  - Langlands.HarishChandra.GK.projectiveResolution
---

# Injective and projective resolutions

The ambient category admits both injective and projective resolutions.

**Proof.** The cofree representation on the underlying vector space provides an embedding into an injective object. In the compact pair complete reducibility splits epimorphisms. Induction carries the resulting projectives to projectives because restriction preserves epimorphisms. The counit on the restriction of a module is surjective by evaluation on $1\otimes v$. $\square$

## Lean verification

[`cofree_injective`](../../../../../lean/SharedGK/Resolutions/Injectives.lean#L33) · [`instEnoughInjectives`](../../../../../lean/SharedGK/Resolutions/Injectives.lean#L67) · [`instEnoughProjectives`](../../../../../lean/SharedGK/Resolutions/Projectives.lean#L82) · [`injectiveResolution`](../../../../../lean/SharedGK/Resolutions/Injectives.lean#L71) · [`projectiveResolution`](../../../../../lean/SharedGK/Resolutions/Projectives.lean#L87)
