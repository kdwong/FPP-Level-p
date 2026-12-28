---
id: classical_fpp.compact_tangent_conjugation
title: Algebraic conjugation of included tangent vectors
kind: lemma
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.classical_pair_def
- classical_fpp.compact_hecke_comodule
source:
  spans:
  - artifact: proof-classicalfpp-liesubpaircovariance
    locator: line 39, ClassicalFPP.GKCoordinates.subpair_inclusion_conjugateTangent
lean:
  repository: fpp
  modules:
  - ClassicalFPP.PointTangentConjugation
  - ClassicalFPP.LieSubpairCovariance
  declarations:
  - ClassicalFPP.conjugateTangent
  - ClassicalFPP.tangentFunctional_conjugateTangent
  - ClassicalFPP.GKCoordinates.inclusion_conjugateTangent
  - ClassicalFPP.GKCoordinates.subpair_adjoint_differential
  - ClassicalFPP.GKCoordinates.subpair_inclusion_conjugateTangent
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Algebraic conjugation of included tangent vectors

**Lemma.** Let $A$ be the coordinate Hopf algebra of an affine group over $\mathbb C$, with counit $\epsilon$ and comultiplication $\Delta$. For linear functionals $f,g:A\to\mathbb C$, write $f*g$ for the convolution $(f\otimes g)\Delta$, with scalar multiplication on the two output factors. If $D:A\to A$ is a derivation satisfying $\Delta D=(D\otimes 1)\Delta$, write $t_D=\epsilon\circ D$ for its tangent functional. For a complex point $p$ the algebraic conjugate $D^p$ satisfies
$$
t_{D^p}=p*t_D*p^{-1}.
$$
Suppose the Lie algebra $\mathfrak g$ of the pair is finite dimensional and has zero center, and the adjoint coaction preserves brackets and differentiates to the action of the tangent inclusion $\iota$. Then $\operatorname{Ad}(p)\iota(D)=\iota(D^p)$.

**Proof.** Let $c_p:A\to A$ be the convolution product of the scalar-valued point $p$ viewed in $A$, the identity on $A$, and the scalar-valued inverse point. Applying $\epsilon$ gives $p*\epsilon*p^{-1}=\epsilon$. Thus precomposition with $c_p$ preserves derivations at the counit. Applying a linear functional to the scalar factors of the convolution gives $t_D\circ c_p=p*t_D*p^{-1}$. Transporting the resulting derivation at the counit to an invariant derivation gives $D^p$. The action of convolution on the adjoint comodule transforms this identity into
$$
\operatorname{ad}(\iota(D^p))
= \operatorname{Ad}(p)\operatorname{ad}(\iota(D))\operatorname{Ad}(p)^{-1}.
$$
Since $\operatorname{Ad}(p)$ preserves the bracket, the right-hand side is $\operatorname{ad}(\operatorname{Ad}(p)\iota(D))$. The zero center makes $\operatorname{ad}$ injective. $\square$

**Lemma.** Let $j:\mathfrak h\hookrightarrow\mathfrak g$ be an inclusion of algebraic pairs at fixed compact group, compatible with the adjoint coactions and tangent inclusions. The identity for the differentiated adjoint coaction and point covariance of the tangent inclusion both pass from $\mathfrak g$ to $\mathfrak h$.

**Proof.** Apply $j$ to the asserted identities in $\mathfrak h$. Equivariance of $j$ commutes with contraction of the coaction by a tangent functional and by evaluation at a point. Compatibility with the tangent inclusions identifies the resulting equations with the given identities in $\mathfrak g$. Injectivity of $j$ gives both assertions. $\square$
