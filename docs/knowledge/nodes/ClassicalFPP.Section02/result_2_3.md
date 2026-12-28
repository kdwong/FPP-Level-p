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
  - artifact: classical-fpp-70
    locator: pp. 3–4, §§2.1–2.2, Theorem 2.3 and equation (1)
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: The assertion concerns algebraic Cartan pairs with finite-dimensional semisimple real Lie algebra
    and nondegenerate complexified Killing form. In the proper case the compact Cartan, compatible positive
    systems, invariant form, real adjoint action, connectedness and separation of points are specified by the
    bottom-layer Cartan hypotheses. The prescribed type is lowest, its weight is $\mu$, and the parabolic contains
    $\mathfrak q_a$. For the categorical statement the complexified coordinate algebra of the ambient group
    is of finite type. Both algebraic groups act through their groups of complex points in the common Harish–Chandra
    category. Its ambient category allows arbitrary algebraic modules in the resolutions. The irreducibility and uniqueness assertions concern the simple constituent containing the prescribed type. Equation (1) holds on the compact intertwiner spaces with one simultaneous normalization. The isotypic comparison is also proved.
lean:
  repository: fpp
  modules:
  - AlgebraicFPP.HCBottomLayer
  - AlgebraicFPP.HCTheorem23
  - AlgebraicFPP
  - SharedGK.FullSignatures
  - SharedGK.LeftCorrespondence
  - SharedGK.MultiplicitySpaces
  - SharedGK.MultiplicityDimension
  - SharedGK.LeftMultiplicitySignatures
  declarations:
  - ClassicalFPP.ABPTV.theorem23
  - ClassicalFPP.theorem23
  - ClassicalFPP.theorem23_algebraic
  - ClassicalFPP.theorem23_proper
  - ClassicalFPP.theorem23_full
  - ClassicalFPP.theorem23_harishChandra
  - ClassicalFPP.theorem23_harishChandra_full
  - ClassicalFPP.theorem23_identity
  - ClassicalFPP.theorem23_signature
  - ClassicalFPP.theorem23_left
  - ClassicalFPP.theorem23_left_signature
  - ClassicalFPP.theorem23_left_multiplicities
  - ClassicalFPP.theorem23_multiplicity_signature
  - ClassicalFPP.theorem23_identity_multiplicities
  - ClassicalFPP.ABPTV.compact_signature_dimension
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Lowest types and bottom-layer signatures

**Statement.** Fix a lowest type of an irreducible $X$ with highest weight $\mu$ and let $\lambda_a=\operatorname{pr}_{C^+}(\mu+2\rho_c-\rho)$. For a $\theta$-stable parabolic $\mathfrak q=\mathfrak l+\mathfrak u\supseteq\mathfrak q_a$, there is a corresponding irreducible Levi module $Z$, unique up to isomorphism. The module $X$ is a subquotient of the normalized left derived induction $\mathcal L_{\mathfrak q,S}(Z)$ for $S=\dim(\mathfrak u\cap\mathfrak k)$, its infinitesimal character is represented by $\Lambda_Z+\rho(\mathfrak u)$, and it is Hermitian if and only if $Z$ is Hermitian. The prescribed lowest Levi weight $\xi$ satisfies $$\lambda_a^L(\xi)=\lambda_a-\rho(\mathfrak u)|_{\mathfrak t},\qquad \mu=\xi+2\rho(\mathfrak u\cap\mathfrak p).$$ Translation by $2\rho(\mathfrak u\cap\mathfrak p)$ identifies the sets of highest weights of the lowest types of $Z$ and $X$. The prescribed lowest $K$-type determines $X$ up to isomorphism among the irreducible subquotients of $\mathcal L_{\mathfrak q,S}(Z)$. For any compact type $V$ and module $Y$ for the same compact group $H$, put $M_Y(V)=\operatorname{Hom}_H(V,Y)$. The multiplicity form $h_V$ of an invariant Hermitian form $h$ on $Y$ is defined by $h(f(v),g(w))=h_V(f,g)a_V(v,w)$ for a fixed positive definite invariant form $a_V$ on $V$. Denote its positive and negative indices at highest weight $\eta$ by $p_Y(\eta)$ and $q_Y(\eta)$. Given a nondegenerate invariant Hermitian form on $X$, a single compatible nondegenerate invariant Hermitian form on $Z$ may be chosen as follows. Whenever the Levi type of weight $\xi+\Delta$ occurs and $\mu+\Delta$ is $K$-dominant, the type of weight $\mu+\Delta$ occurs in $X$ and $$p_X(\mu+\Delta)\ge p_Z(\xi+\Delta),\qquad q_X(\mu+\Delta)\ge q_Z(\xi+\Delta).$$ The inequalities hold already on the space of intertwiners whose images lie in the bottom layer of the selected quotient. For $\mathfrak q=\mathfrak g$, $S=0$ and the two inequalities are equalities.

**Proof.**

1. Work in the abelian category of algebraic $(\mathfrak g,K)$-modules and its full Serre subcategory of Harish–Chandra modules. For any Harish–Chandra module the underlying algebraic module has the same Lie algebra and group actions. Its coaction is determined uniquely by the rational group action. Thus calculations with matrix coefficients apply to the specified modules and their morphisms. Suppose first that the parabolic is proper. Put $r=\dim(\mathfrak u\cap\mathfrak p)$ and $\xi=\mu-2\rho(\mathfrak u\cap\mathfrak p)$. The prescribed-type comparison for nilradical cohomology selects a simple Levi subquotient $Z$ of $H^r(\mathfrak u,X)$ with a compact Levi type of highest weight $\xi$. The finiteness theorem for these subquotients makes $Z$ a Harish–Chandra module. The projected parameter for this Levi type is $\lambda_a-\rho(\mathfrak u)|_{\mathfrak t}$. Choose a parameter $\Lambda_Z$ for the central character of $Z$. The central character comparison gives the shift by $\rho(\mathfrak u)$.
2. First consider right induction. Write $M=R^S_{\mathfrak q}(Z)$. The selection theorem gives a monomorphism $i\colon T\to M$ and an epimorphism $p\colon T\to X$. On multiplicity spaces for the prescribed type both maps are bijective. Thus every simple subquotient of $M$ containing that type is isomorphic to $X$. The restricted counit recovers the prescribed Levi subquotient from a corresponding datum. Uniqueness of that subquotient with the specified type proves uniqueness of $Z$.
3. Let $b$ be the compact bottom-layer morphism for right induction obtained by applying the derived Zuckerman functor in degree $S$ to the comparison from induction for the opposite compact parabolic to the restriction of normalized coinduction. The comparison of adjunction counits and injective resolutions identifies its range with the one calculated by matrix coefficients. Its image in the selected quotient is $p(i^{-1}(\operatorname{im}b))$. In compact degree zero the degree-zero comparison gives the two lowest-type assertions and the comparison of invariant forms directly. In positive degree the projected-parameter calculation for Levi types of norm at most that of the prescribed type gives the forward and inverse lowest-type assertions. For the remaining dominant shifts the restricted counit, applied on finite pieces of the Poincaré–Birkhoff–Witt filtration, gives the reverse multiplicity inequality. Together with the compact injection this preserves the required multiplicities in the same quotient.
4. Hermitian duality for the selected subquotient gives the equivalence of Hermiticity. The comparison from left to right induction is an isomorphism on the prescribed multiplicity spaces and identifies the compact bottom-layer images. Pulling the selected subquotient back along the comparison therefore preserves the image $I=p(i^{-1}(\operatorname{im} b))$. It gives a realization for left induction, with the same uniqueness and lowest-type properties.
5. Fix the ambient form $h_X$. Normalize the form $h_Z$ by the comparison pairing before choosing $\Delta$. For corresponding types $U,V$, simultaneous cancellation of the determinant twists and a section of the compact coinvariant quotient give an injection $a\colon U\to V$. A linear lift on multiplicity spaces gives a linear map $j\colon M_Z(U)\to M_X(V)$ such that $(jf)(V)\subseteq I$ and $$h_X((jf)(av),(jg)(aw))=c\,h_Z(f(v),g(w))$$ for $c>0$. Fix a nonzero $v\in U$ and put $w=v$. By the defining factorization, the pullback of the ambient multiplicity form by $j$ is the Levi multiplicity form multiplied by $c\,a_U(v,v)/a_V(av,av)>0$. Every definite subspace therefore maps injectively to a subspace of the same sign and dimension. Taking maximal dimensions gives both inequalities of (1).
6. For the full parabolic the nilradical is zero. The determinant twist is trivial. Evaluation gives natural isomorphisms from both normalized induction functors in degree zero to the identity. Composition with these isomorphisms and their inverses identifies the compact intertwiners, the multiplicity forms and hence also the isotypic spaces. Pullback of the given form then identifies definite subspaces of each sign and preserves their dimensions. $\square$

**Scope.** The assertion concerns algebraic Cartan pairs with finite-dimensional semisimple real Lie algebra and nondegenerate complexified Killing form. In the proper case the compact Cartan, compatible positive systems, invariant form, real adjoint action, connectedness and separation of points are specified by the bottom-layer Cartan hypotheses. The prescribed type is lowest, its weight is $\mu$, and the parabolic contains $\mathfrak q_a$. For the categorical statement the complexified coordinate algebra of the ambient group is of finite type. Both algebraic groups act through their groups of complex points in the common Harish–Chandra category. Its ambient category allows arbitrary algebraic modules in the resolutions. The irreducibility and uniqueness assertions concern the simple constituent containing the prescribed type. Equation (1) holds on the compact intertwiner spaces with one simultaneous normalization. The isotypic comparison is also proved.

**Existing declarations.** `ClassicalFPP.ABPTV.Theorem23Statement`, `ClassicalFPP.ABPTV.Selected`, `ClassicalFPP.theorem23_harishChandra`, `ClassicalFPP.theorem23_harishChandra_full`, `ClassicalFPP.theorem23_identity`, `ClassicalFPP.theorem23_signature`, `ClassicalFPP.ABPTV.SignatureInclusion.normalized`, `ClassicalFPP.theorem23_left`, `ClassicalFPP.theorem23_left_signature`, `ClassicalFPP.theorem23_left_multiplicities`, `ClassicalFPP.theorem23_multiplicity_signature`, `ClassicalFPP.theorem23_identity_multiplicities`, `ClassicalFPP.ABPTV.compact_signature_dimension`.

**Direct dependencies.** [[node:classical_fpp.result_2_1|Definition 2.1]], [[node:classical_fpp.external_bottom_layer_statement|The proposition for the lowest-type and bottom-layer theorem]], [[node:classical_fpp.bottom|Signature on the selected bottom layer]], [[node:classical_fpp.cohom|Normalized cohomological induction and weakly good realizations]].

[Paper, p. 3](../../../../paper/FPP_Classical_Revised.pdf#page=3) · [TeX source, line 169](../../../../paper/FPP_Classical_Revised.tex#L169).
