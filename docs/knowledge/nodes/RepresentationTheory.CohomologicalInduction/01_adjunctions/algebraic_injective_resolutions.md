---
id: classical_fpp.algebraic_injective_resolutions
title: Injective resolutions and existence of algebraic cohomological induction
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.rational_right_adjoints
- classical_fpp.rational_pair_subquotients
source:
  spans:
  - artifact: proof-classicalfpp-rationalresolution
    locator: line 107, ClassicalFPP.ProperThetaStableParabolic.exists_isCohomologicallyInduced
lean:
  repository: fpp
  modules:
  - SharedGK.Resolutions.Injectives
  - ClassicalFPP.RationalInjectives
  - ClassicalFPP.RationalResolution
  declarations:
  - Langlands.HarishChandra.GK.cofree_injective
  - ClassicalFPP.Representations.exists_injective_embedding
  - ClassicalFPP.Representations.algebraicInjectiveResolution
  - ClassicalFPP.ProperThetaStableParabolic.exists_isCohomologicallyInduced
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Existence of normalized cohomological induction

**Theorem.** Let $(\mathfrak g,K)$ be the algebraic pair of a real semisimple Lie algebra, with $K$ the complexified maximal compact group. Fix a proper $\theta$-stable parabolic $\mathfrak q=\mathfrak l\oplus\mathfrak u$, and let $M$ be its compact Levi subgroup in $K$. Write $\mathcal C(\mathfrak a,H)$ for the category of algebraic $(\mathfrak a,H)$-modules. For $Z\in\mathcal C(\mathfrak l,M)$ set
$$
Z^\#=Z\otimes\bigwedge^{\dim\mathfrak u}\mathfrak u,\qquad
C_{\mathfrak q}(Z)=\operatorname{Coind}_{(\mathfrak q,M)}^{(\mathfrak g,M)}Z^\# .
$$
Here $\mathfrak u$ acts trivially on $Z^\#$, and $\operatorname{Coind}$ is the right adjoint of restriction along $\mathfrak q\hookrightarrow\mathfrak g$. Let $\Gamma_M^K$ be the right adjoint of restriction from $\mathcal C(\mathfrak g,K)$ to $\mathcal C(\mathfrak g,M)$. There exists an injective resolution $0\to C_{\mathfrak q}(Z)\to I^0\to I^1\to\cdots$ in $\mathcal C(\mathfrak g,M)$. For each $n\ge0$, the normalized cohomologically induced module is realized in $\mathcal C(\mathfrak g,K)$ by
$$
\mathcal R_{\mathfrak q}^{\,n}(Z)=H^n(\Gamma_M^K I^\bullet)
=\frac{\ker(\Gamma_M^K d^n)}{\operatorname{im}(\Gamma_M^K d^{n-1})},
\qquad I^{-1}=0 .
$$

**Proof.** The forgetful functor to complex vector spaces has a right adjoint $J$. The unit $A\to J(A)$, with $A$ viewed on the right as a vector space, is injective by the counit identity. Since a linear map extends across a vector-space inclusion, adjunction makes $J(A)$ injective. Applying this embedding successively to cokernels constructs $I^\bullet$. Applying $\Gamma_M^K$ term by term gives the displayed cohomology in the category of algebraic pair modules. $\square$

**Scope.** This construction allows arbitrary algebraic Levi modules and all degrees $n\ge0$.
