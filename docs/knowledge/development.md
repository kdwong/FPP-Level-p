# Order of formalization

~~~mermaid
flowchart TB
    compact["Exact compact multiplicities"] --> image["Compact blocks of the long intertwiner"]
    langlands["Selected tempered datum and Langlands image theorem"] --> image
    image --> deformation["Theorem 2.8 · residual deformation"]
    rankone["Projected rank-one actions and singular reorderings"] --> deformation
    inertia["Constant rank and Hermitian inertia"] --> deformation
    deformation --> residual["Residual classical families · §§6–10"]
    unitary["Oriented unitary witnesses · §3"] --> residual
    bottom["Selected bottom-layer signature"] --> residual
    residual --> main["Theorem 1.1"]
    transfer["Type A and complex-group transfer · §§4–5"] --> main
    descent["Compact forms and finite central descent · §11"] --> main
    main --> product["Corollary 11.2 · finite central quotients of products"]
~~~

## 1. The compact types and the selected quotient

Fix an algebraic Harish–Chandra pair, its real form and its compact weight lattice. Define the infinitesimal character by the scalar action of the center, and the tested space by compact multiplicity evaluation. For the compact group of a Levi retain its component action. Specialization of the existing [first-level lemma](nodes/ClassicalFPP.Foundations/first_level_core.md) then removes all repetition in passing from signed vectors to the conclusion of Theorem 1.1. [Algebraic prerequisites](foundations.md)

For normalized Langlands data in standard order, let $A:S\to S'$ be the long intertwiner. Prove, or supply as a named external theorem in a conditional development, a single isomorphism of algebraic modules $\operatorname{im}A\simeq J$. Here $J$ is the classified irreducible quotient; it is defined independently of the map $A$. When real exponents coincide, first select the tempered summand containing the prescribed multiplicity-one type. For $\tau$ irreducible let $M_\tau(V)=\operatorname{Hom}_K(\tau,V)$. The [checked equivalence](nodes/ClassicalFPP.Foundations/image_core.md) now gives

$$
\dim M_\tau(J)=\dim M_\tau(\operatorname{im}A)
=\operatorname{rank}\bigl(M_\tau(A)\bigr).
$$

This proof requires complete reducibility of the compact restriction of $S$. Neither the Lie-module irreducibility assertion nor a constant-rank assertion is required of the compact multiplicity lemma. [Long-intertwiner image](staged/ClassicalFPP.Foundations/image.md) · [Tempered selection and reordering](paper/02.md#result-2-6)

## 2. One deformation theorem for all residual families

Let $S(v)=I_P(\sigma,\nu_0+vz)$ for $v\ge0$. In the compact realization the source multiplicities are fixed. For each application specify the lowest type $U$, the detecting type $\tau$ and the selected irreducible quotient $J(v)$. The family proof supplies exactly (D1)–(D5) in [Theorem 2.8](paper/02.md#result-2-8). In particular, injectivity of the complementary factor must hold on every contributing local copy of $\tau$.

Factor the long map as $C(v)B(v)$. The moving character is central on the internal Levi, so its internal compact multiplicity map $B_\tau$ is fixed in the chosen identifications. Injectivity on its image gives $\operatorname{rank}(C_\tau(v)B_\tau)=\operatorname{rank}B_\tau$. Apply the preceding dimension identity after the selected reordering at each singular face. Next realize a local basis of $J(v)[\tau]$ by projected enveloping-algebra translates of $U$. The Gram entries on the chosen translates are polynomial in $v$, and their matrix stays nonsingular on a neighbourhood of the initial point. Constant dimension then gives local constancy of inertia. The nonzero projected multiplication coefficient yields a negative quadratic leading term. Connectedness brings the negative index back to $v=0$. [Detailed proof and hypotheses](paper/02.md#result-2-8)

Use this theorem once per detecting type. Prove compact dominance and ambient tensor occurrence before applying the [bottom-layer embedding](staged/ClassicalFPP.Foundations/bottom.md) to transport the two signs to the selected ambient constituent.

**Algebraic compact-picture metric.** The norm in (2.5) can be treated on compact-finite sections. On the algebra of representative functions of $K_0$ let $m$ be projection onto the trivial summand, normalized by $m(1)=1$. On matrix coefficients, compact Schur orthogonality gives $m(\overline f f)>0$ for every nonzero representative function $f$. A compact-finite section takes values in a finite-dimensional subspace of the inducing space, so the same calculation with a positive compact-fiber form gives its squared norm. Multiplication by the real function $k\mapsto z((\operatorname{Ad}(k^{-1})Y)_{\mathfrak a})$ is self-adjoint for this form. Prove the identification of this multiplication map with the leading coefficient of the actual Lie algebra action in Lemma 2.2. This supplies the positive auxiliary metric used to obtain the negative leading term, independently of the indefinite invariant form on the quotient.

## 3. Independent family proofs

| Part | First obligation | Result to apply in the final proof |
|---|---|---|
| Unitary blocks | Establish the row, direction and two outer boundary inequalities for the specified negative compact type in Proposition 3.3. | [Proposition 3.3 and the spectral cuts](paper/03.md#result-3-3) |
| Real and complex type $A$; complex classical groups | Prove the signature on the indicated general linear compact types. For a missing complex simple root, the strict exterior pairings of Lemma 5.1 give a proper realization in the weakly good range. | [Theorem 4.3](paper/04.md#result-4-3), [Theorem 5.2](paper/05.md#result-5-2) |
| Split symplectic | Separate the two residual forms, verify the two-column maps and exclude every additional local end type. | [Theorem 6.7](paper/06.md#result-6-7) |
| Quaternionic symplectic | Retain the exceptional content-one and content-one-half blocks. Verify the primitive wedge or contraction at the nonnegativity wall. | [Theorem 7.4](paper/07.md#result-7-4) |
| Integral orthogonal | Verify the signed middle Hodge summand, the moving-zero case and the reflection giving Hermiticity in odd–odd signature. | [Theorem 8.5](paper/08.md#result-8-5) |
| Genuine spin | Identify the one-line projected Clifford action in Lemma 9.1, the two-plane coefficient in Lemma 9.4 and the orientation summand at simultaneous sorting equalities. | [Theorem 9.7](paper/09.md#result-9-7) |
| Quaternionic orthogonal | Establish the residual character direction, the threshold of the end operator and ambient dominance at the isolated zero. | [Theorem 10.2](paper/10.md#result-10-2) |

## 4. Global forms and refinements

In the compact case Borel–Weil gives a proper realization with all shifted pairings strictly positive, hence weakly good. For the other forms, pass to the maximal linear form of each Lie algebra. Lemma 11.1 descends both the tested space and actual weakly good realizations through the finite central kernel, including on the walls. The resulting simple-group theorem has precisely the hypotheses displayed in [Theorem 1.1](paper/01.md#result-1-1). In [Corollary 11.2](paper/11.md#result-11-2), a proper weakly good realization of a factor extends to one of the product by taking the full Lie algebras on the remaining factors. Tensor the two sign witnesses in a violating factor with fixed nonisotropic lowest-type vectors in the remaining factors.

The spherical refinements in [Corollary 7.5](paper/07.md#result-7-5) and [Corollary A.1](paper/A.md#result-a-1) hold without a hypothesis on cohomological induction. [Theorem A.2](paper/A.md#result-a-2) requires its own endpoint and Dirac-square results. None of these refinements is a prerequisite for the simple-group theorem.
