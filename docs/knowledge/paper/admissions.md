# Admissions and external representation-theoretic inputs

The deformation argument uses the following two external theorems. The [register of assumed inputs](admissions.json) also lists the supplied Salamanca–Riba–Vogan assertions for Lemma 4.4 and the Knapp–Stein inputs for Lemmas 4.8 and 4.9.

**Assumption 1 (Langlands image theorem).** Group equal real exponents into their tempered Levi and select an irreducible tempered datum. Let $S$ be the resulting standard module, with parameter strictly positive in the remaining simple directions, let $J$ be its independently defined irreducible Langlands quotient, and let $A:S\to S'$ be the normalized long standard intertwiner to the opposite induced module. There is an isomorphism of Harish–Chandra modules

$$\operatorname{im}A\simeq J.$$

**Assumption 2 (ABPTV factorization).** Let $w=s_{\alpha_m}\cdots s_{\alpha_1}$ be a reduced Weyl expression and put $w^{(j)}=s_{\alpha_j}\cdots s_{\alpha_1}$, with $w^{(0)}=1$. For the normalized standard intertwiners used in the development,

$$T(w,\delta,\nu)=T(s_{\alpha_m},w^{(m-1)}\delta,w^{(m-1)}\nu)\circ\cdots\circ T(s_{\alpha_1},\delta,\nu).$$

This is the meromorphic identity of [ABPTV, Equation (13.12), p. 739](https://doi.org/10.1090/S0894-0347-06-00530-3), together with its induced identity on compact multiplicity spaces. At a particular parameter, specialization requires regularity of every factor occurring in the composition.

The identification of the induced Hermitian form and its radical, the required regularity and injectivity on detecting compact types, and the comparisons under fixed Weyl identifications remain separate obligations.

- [The image of the normalized long intertwiner](../staged/ClassicalFPP.Foundations/image.md) is assumed as specified above. [Compact multiplicity in its image](../nodes/ClassicalFPP.Foundations/image_core.md) is proved in Lean under complete reducibility.
- [Normalized cohomological induction](../staged/ClassicalFPP.Foundations/cohom.md) specifies the nonnegative shifted coroot inequalities and the isomorphism required of a proper weakly good realization. The [passage from strict to weak inequalities](../nodes/ClassicalFPP.Foundations/weak_range_core.md) is proved in Lean for supplied realizations and pairings. The [bottom-layer signature embedding](../staged/ClassicalFPP.Foundations/bottom.md) gives the compact weight shift and identifies the selected constituent.

## Results cited in the paper

Proposition 4.5 takes the proper-parabolic part of Theorem 2.3, the selected-constituent comparison in stages, the joint SR–V ordinary realization, and the unitary-group classification and signature assertions as explicit hypotheses. The signature assertions are the directional and boundary forms specified in Theorems 3.1 and 3.2. The register gives the scope and literature citation of each input. [Assumption register](admissions.json) · [Preliminaries](02.md) · [Unitary and boundary witnesses](03.md#result-3-1) · [Proposition 4.5](04.md#result-4-5)

Theorem 2.4 is the Cartan-twist criterion. Section 10 invokes Wong for the unitary family and Dong–Wong for complex classical groups. [Literature](../references.md)

For Theorem 3.12, verify the fixed tempered selection at zero, regularity and invertibility of both reorderings, and injectivity on each contributing local compact type. The negative vector at zero must lie in the selected quotient. Its transfer requires dominance and occurrence of the shifted weight in the ambient tensor product. The spin end and the orientation at equality are specified in Lemmas 7.1, 7.4 and 7.5. [Theorem 3.12](03.md#result-3-12) · [Genuine spin data](07.md)

## Knapp--Stein inputs for Lemmas 4.8 and 4.9

**Holomorphic symplectic series and the Knapp--Stein compact realization.** For positive symplectic rank, the holomorphic discrete series of Sp(2m,R) with lowest U(m)-type det^(m+1) enters normalized induction to Sp(2m+2,R). Knapp--Stein's compact-picture theorem supplies the meromorphic standard intertwining family and its parabolic-evaluation, compact-differential, compact-covariance, and source-type normalization identities. [Published source](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf).

**Knapp--Stein existence and normalization for the plane exchange.** For the discrete-series plane of lowest circle weights +/-k, k>=2, and a real line, Knapp--Stein's standard operator on the compact induced module is regular on a nonempty open parameter set. It intertwines the normalized actions of the parabolic and its opposite, fixes the normalized source-type inclusion, and acts on the fixed target-type inclusion by a meromorphic scalar function. [Published source](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf).

The target factors and the inverse-transpose equivalence are proved in Lean. The cited existence and compact-realization characterizations remain explicit axioms.
