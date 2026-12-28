---
id: classical_fpp.compact_section_evaluation
title: Compact sections and their evaluation isomorphism
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.rational_compact_induction
source:
  spans:
  - artifact: proof-classicalfpp-coinducedsections
    locator: line 53, ClassicalFPP.CompactSections.fibreEquivOfOccurrence_apply
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CoinducedSections
  declarations:
  - ClassicalFPP.CompactSections.leftSection_covariant
  - ClassicalFPP.CompactSections.leftSection_action
  - ClassicalFPP.CompactSections.leftSection_lift
  - ClassicalFPP.CompactSections.intertwiner_eq_of_evaluation
  - ClassicalFPP.CompactSections.fibreEquivOfOccurrence
  - ClassicalFPP.CompactSections.fibreEquivOfOccurrence_apply
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Compact sections and their evaluation isomorphism

**Statement.** Let $i:M\to K$ be a group homomorphism, and let $(\mu,V)$ and $(\sigma,E)$ be complex representations of $K$ and $M$. In the left-section realization of $\operatorname{Coind}_M^K\sigma$, the sections satisfy $s(ki(m))=\sigma(m^{-1})s(k)$ and $(g s)(k)=s(g^{-1}k)$. Evaluation gives mutually inverse maps
$$
\begin{aligned}
\operatorname{Hom}_K(V,\operatorname{Coind}_M^K\sigma)&\ \cong\ \operatorname{Hom}_M(V|_M,E),\\
(\operatorname{ev}_1 T)(v)&=(Tv)(1),\\
(\operatorname{ev}_1^{-1}\phi)(v)(k)&=\phi(\mu(k^{-1})v).
\end{aligned}
$$
If $V|_M$ and $E$ are irreducible and $T\ne0$, then $v\mapsto(Tv)(1)$ is an $M$-isomorphism.

**Proof plan.**

1. Apply inversion to the existing coinduced representation and Frobenius isomorphism. The evaluation map of a nonzero occurrence is nonzero; irreducibility makes it bijective. $\square$

**Scope.** The inducing representation and evaluation map are retained. No smoothness, compactness, or identification with a parabolic principal series is assumed in these group-representation assertions.
