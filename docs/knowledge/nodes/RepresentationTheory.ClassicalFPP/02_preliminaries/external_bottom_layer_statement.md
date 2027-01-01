---
id: classical_fpp.external_bottom_layer_statement
title: The proposition for the lowest-type and bottom-layer theorem
kind: definition
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.bottom
- classical_fpp.cohom
- classical_fpp.rational_level_def
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 4, Theorem 2.3
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactBottomCartan
  - AlgebraicFPP.HCBottomLayer
  declarations:
  - ClassicalFPP.BottomLayerCartan.IsLambdaA
  - ClassicalFPP.ABPTV.BottomLayerSubquotient.bottomLayerImage
  - ClassicalFPP.ABPTV.CorrespondingLeviDatum
  - ClassicalFPP.ABPTV.CorrespondingLeviDatum.HasBottomLayerSignatures
  - ClassicalFPP.ABPTV.FullParabolicBottomLayerStatement
  - ClassicalFPP.ABPTV.Theorem23Statement
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

**Statement.** Let $X$ be irreducible with lowest $K$-type of highest weight $\mu$. For a compatible positive system making $\mu+2\rho_c$ dominant, let
```math
\lambda_a(\mu)=\mathrm{pr}_{C^+}(\mu+2\rho_c-\rho).
```
Here $C^+$ is the closed chamber on the real compact weight space, and the sum defining $\rho$ retains the multiplicities of the restricted roots. For $\mathfrak q=\mathfrak l+\mathfrak u\supseteq\mathfrak q_a$ with compact Levi subgroup $K_L$, the proposition selects an irreducible Levi Harish–Chandra module $Z$ with prescribed lowest $K_L$-weight $\xi$. Write $S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)$ and $R_{\mathfrak q}^S$ for normalized cohomological induction. The proposition asserts
```math
\begin{gathered}
X\text{ is a subquotient of }R_{\mathfrak q}^S(Z),\qquad
\xi+2\rho(\mathfrak u\cap\mathfrak p)=\mu,\qquad
\Lambda_X=\Lambda_Z+\rho(\mathfrak u)\text{ as representatives},\\
\lambda_a^L(\xi)=\lambda_a(\mu)-\rho(\mathfrak u)|_{\mathfrak t},\qquad
X\text{ is Hermitian}\iff Z\text{ is Hermitian}.
\end{gathered}
```
The Levi module is unique up to isomorphism for this correspondence. Conversely, $X$ is the unique irreducible subquotient of $R_{\mathfrak q}^S(Z)$ containing the prescribed lowest type, up to isomorphism. Translation by $2\rho(\mathfrak u\cap\mathfrak p)$ gives a bijection between the sets of highest weights of the lowest $K_L$-types of $Z$ and the lowest $K$-types of $X$.

If $N\subset R_{\mathfrak q}^S(Z)$ and $q_X\colon N\twoheadrightarrow X$ realize the selected constituent, the bottom-layer image in $X$ is $q_X(N\cap\mathrm{im}\,b_{\mathfrak q,Z})$, where $b_{\mathfrak q,Z}$ is the compact bottom-layer map into $R_{\mathfrak q}^S(Z)$. For any occurring $K_L$-type of weight $\xi+\Delta$ with $\mu+\Delta$ dominant, there is an injection $j_\Delta$ from its Levi isotypic space into $X[\mu+\Delta]$ with image in this bottom layer. Given nondegenerate invariant Hermitian forms $h_X,h_Z$, the injections preserve the forms with one common scalar $c\in\mathbb R^\times$,
```math
h_X(j_\Delta v,j_\Delta w)=c\,h_Z(v,w).
```
The full parabolic has $S=0$, $Z=X$, and identical types and forms.

**Construction.**

1. Map the compact Cartan into the full Cartan and into the compact Levi. Use the weight of $\det(\mathfrak u\cap\mathfrak p)$ for the compact shift.
2. Intersect the range of the compact bottom-layer map with the selected submodule and pass to the quotient.

**Scope.** The proposition is stated for semisimple ambient algebraic Cartan pairs with compatible Cartan and parabolic data and connected compact groups. The Levi subgroups may be reductive. The proof is given in [Theorem 2.3](../../../paper/02.md#L35). [Salamanca-Riba–Vogan, Propositions 2.8, 2.12 and Theorem 2.13](https://annals.math.princeton.edu/articles/13040).
