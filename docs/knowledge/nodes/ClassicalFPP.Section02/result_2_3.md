---
id: classical_fpp.result_2_3
title: Theorem 2.3 — Lowest types and bottom-layer signatures
kind: theorem
status: proved
primary_topic: ClassicalFPP.Section02
topics:
- ClassicalFPP.Section02
uses:
- classical_fpp.result_2_1
- classical_fpp.external_bottom_layer_statement
- classical_fpp.bottom
- classical_fpp.cohom
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 3, Theorem 2.3
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: The assertion concerns algebraic Cartan pairs with finite-dimensional semisimple real Lie algebra
    and nondegenerate complexified Killing form. In the proper case the compact Cartan, compatible positive
    systems, invariant form, real adjoint action, connectedness and separation of points are specified by the
    bottom-layer Cartan hypotheses. The prescribed type is lowest, its weight is $\mu$, and the parabolic contains
    $\mathfrak q_a$. For the categorical statement the complexified coordinate algebra of the ambient group
    is of finite type. Both algebraic groups act through their groups of complex points in the common Harish–Chandra
    category. Its ambient category allows arbitrary algebraic modules in the resolutions. The statement does
    not assert irreducibility of the entire induced module. The signature comparison is an embedding with one
    simultaneous normalization.
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SelectedRelativeIrreducible
  - AlgebraicFPP
  - SharedGK.FullSignatures
  declarations:
  - ClassicalFPP.theorem23
  - ClassicalFPP.theorem23_algebraic
  - ClassicalFPP.theorem23_proper
  - ClassicalFPP.theorem23_full
  - ClassicalFPP.theorem23_harishChandra
  - ClassicalFPP.theorem23_harishChandra_full
  - ClassicalFPP.theorem23_identity
  - ClassicalFPP.theorem23_signature
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Lowest types and bottom-layer signatures

**Statement.** Fix a lowest type of an irreducible $X$ with highest weight $\mu$ and let $\lambda_a=\operatorname{pr}_{C^+}(\mu+2\rho_c-\rho)$. For a $\theta$-stable parabolic $\mathfrak q=\mathfrak l+\mathfrak u\supseteq\mathfrak q_a$, there is a corresponding irreducible Levi module $Z$, unique up to isomorphism. The module $X$ is a subquotient of the normalized induction $R^S_{\mathfrak q}(Z)$ for $S=\dim(\mathfrak u\cap\mathfrak k)$, its infinitesimal character is represented by $\Lambda_Z+\rho(\mathfrak u)$, and it is Hermitian if and only if $Z$ is Hermitian. The prescribed lowest Levi weight $\xi$ satisfies $$\lambda_a^L(\xi)=\lambda_a-\rho(\mathfrak u)|_{\mathfrak t},\qquad \mu=\xi+2\rho(\mathfrak u\cap\mathfrak p).$$ Translation by $2\rho(\mathfrak u\cap\mathfrak p)$ identifies the sets of highest weights of the lowest types of $Z$ and $X$. The prescribed lowest $K$-type determines $X$ up to isomorphism among the irreducible subquotients of $R^S_{\mathfrak q}(Z)$. For each occurring Levi type of weight $\xi+\Delta$ with $\mu+\Delta$ dominant, its isotypic space has an injection $j_\Delta$ into the bottom-layer image in $X[\mu+\Delta]$. Given nondegenerate invariant Hermitian forms, one common $c\in\mathbb R^\times$ satisfies $$h_X(j_\Delta v,j_\Delta w)=c\,h_Z(v,w).$$ With compatible normalization this gives $\operatorname{sig}_X(\mu+\Delta)\supseteq\operatorname{sig}_Z(\xi+\Delta)$. For $\mathfrak q=\mathfrak g$, $S=0$ and $Z=X$ with identical types and forms.

**Proof.**

1. Suppose first that the parabolic is proper. Put $r=\dim(\mathfrak u\cap\mathfrak p)$ and $\xi=\mu-2\rho(\mathfrak u\cap\mathfrak p)$. The prescribed-type comparison for nilradical cohomology selects a simple Levi subquotient $Z$ of $H^r(\mathfrak u,X)$ with a compact Levi type of highest weight $\xi$. The finiteness theorem for these subquotients makes $Z$ a Harish–Chandra module. The projected parameter for this Levi type is $\lambda_a-\rho(\mathfrak u)|_{\mathfrak t}$. Choose a parameter $\Lambda_Z$ for the central character of $Z$. The central character comparison gives the shift by $\rho(\mathfrak u)$.
2. Write $M=R^S_{\mathfrak q}(Z)$. The selection theorem gives a monomorphism $i\colon T\to M$ and an epimorphism $p\colon T\to X$. On multiplicity spaces for the prescribed type both maps are bijective. Thus every simple subquotient of $M$ containing that type is isomorphic to $X$. The restricted counit recovers the prescribed Levi subquotient from a corresponding datum. Uniqueness of that subquotient with the specified type proves uniqueness of $Z$.
3. Let $b$ be the compact bottom-layer morphism obtained by applying the derived Zuckerman functor in degree $S$ to the comparison from induction for the opposite compact parabolic to the restriction of normalized coinduction. The comparison of adjunction counits and injective resolutions identifies its range with the one calculated by matrix coefficients. Its image in the selected quotient is $p(i^{-1}(\operatorname{im}b))$. In compact degree zero the degree-zero comparison gives the two lowest-type assertions and the comparison of invariant forms directly. In positive degree the projected-parameter calculation for Levi types of norm at most that of the prescribed type gives the forward and inverse lowest-type assertions. For the remaining dominant shifts the restricted counit, applied on finite pieces of the Poincaré–Birkhoff–Witt filtration, gives the reverse multiplicity inequality. Together with the compact injection this preserves the required multiplicities in the same quotient.
4. Hermitian duality for the selected subquotient gives the equivalence of Hermiticity. Restriction of the comparison pairing to the compact image gives the stated embeddings in $p(i^{-1}(\operatorname{im} b))$. The scalar relating the invariant forms is fixed on the irreducible datum before restriction to individual types. Rescale one form accordingly. For corresponding isotypic spaces $S_0$ and $T_0$, let $I=p(i^{-1}(\operatorname{im} b))$. A definite subspace of $S_0$ maps isometrically into $T_0\cap I$. Taking maximal dimensions for each sign gives $$\operatorname{sig}(S_0)\leq\operatorname{sig}(T_0\cap I)\leq\operatorname{sig}(T_0)$$ in the componentwise order. This proof allows the restriction to $T_0\cap I$ to be degenerate.
5. For the full parabolic the nilradical is zero. The determinant twist is trivial. Evaluation gives natural isomorphisms from both normalized induction functors in degree zero to the identity. Composition with these isomorphisms and their inverses identifies the compact intertwiners, hence the isotypic spaces. Pullback of the given form then identifies definite subspaces of each sign and preserves their dimensions. $\square$

**Scope.** The assertion concerns algebraic Cartan pairs with finite-dimensional semisimple real Lie algebra and nondegenerate complexified Killing form. In the proper case the compact Cartan, compatible positive systems, invariant form, real adjoint action, connectedness and separation of points are specified by the bottom-layer Cartan hypotheses. The prescribed type is lowest, its weight is $\mu$, and the parabolic contains $\mathfrak q_a$. For the categorical statement the complexified coordinate algebra of the ambient group is of finite type. Both algebraic groups act through their groups of complex points in the common Harish–Chandra category. Its ambient category allows arbitrary algebraic modules in the resolutions. The statement does not assert irreducibility of the entire induced module. The signature comparison is an embedding with one simultaneous normalization.

**Existing declarations.** `ClassicalFPP.Theorem23Statement`, `ClassicalFPP.ABPTV.Selected`, `ClassicalFPP.theorem23_harishChandra`, `ClassicalFPP.theorem23_harishChandra_full`, `ClassicalFPP.theorem23_identity`, `ClassicalFPP.theorem23_signature`, `ClassicalFPP.ABPTV.SignatureInclusion.normalized`.

**Direct dependencies.** [[node:classical_fpp.result_2_1|Definition 2.1]], [[node:classical_fpp.external_bottom_layer_statement|The proposition for the lowest-type and bottom-layer theorem]], [[node:classical_fpp.bottom|Signature on the selected bottom layer]], [[node:classical_fpp.cohom|Normalized cohomological induction and weakly good realizations]].

[Paper, p. 3](../../../../paper/FPP_Classical_Revised.pdf#page=3) · [TeX source, line 169](../../../../paper/FPP_Classical_Revised.tex#L169).
