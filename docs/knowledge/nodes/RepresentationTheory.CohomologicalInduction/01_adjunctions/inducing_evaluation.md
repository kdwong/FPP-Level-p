---
id: classical_fpp.inducing_evaluation
title: Normalized parabolic evaluation in stages
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.levi_inducing_stages
- classical_fpp.nested_compact_stages
source:
  spans:
  - artifact: proof-classicalfpp-nestedparabolictangent
    locator: line 38, ClassicalFPP.MatrixNormalization.surjective_nestedBlockOrthogonal_tangentSum
lean:
  repository: fpp
  modules:
  - ClassicalFPP.NormalizedInducingEvaluation
  - ClassicalFPP.NestedInducingEvaluation
  - ClassicalFPP.NestedParabolicTangent
  declarations:
  - ClassicalFPP.NormalizedParabolic.normalizedInducingEvaluation_real
  - ClassicalFPP.NormalizedParabolic.normalizedInducingEvaluation
  - ClassicalFPP.MatrixNormalization.nestedLeviStageProjection_subtype
  - ClassicalFPP.MatrixNormalization.contMDiff_nestedLeviStage_subtype
  - ClassicalFPP.MatrixNormalization.normalizedNestedInducingEvaluation
  - ClassicalFPP.MatrixNormalization.surjective_nestedBlockOrthogonal_tangentSum
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Normalized parabolic evaluation in stages

**Definition.** For a real Lie group $H$, put $\mathfrak h_{\mathbb C}=\mathbb C\otimes_{\mathbb R}\operatorname{Lie}(H)$. If $p:P\to L$ is a smooth homomorphism, $\chi:P\to\mathbb C^\times$ is a smooth character and $\tau:\mathfrak l_{\mathbb C}\to\operatorname{End}_{\mathbb C}(U)$ is a Lie algebra representation, define the normalized inducing action by
$$
N(p,\chi,\tau)(X)=\tau(dp_{\mathbb C}X)+d\chi_{\mathbb C}(X)\operatorname{id}_U.
$$
Here $d\chi$ uses the canonical identification $\operatorname{Lie}(\mathbb C^\times)=\mathbb C$, and the subscript $\mathbb C$ denotes complex-linear extension of a differential.

**Theorem.** Let $R,P,Q,L$ be real Lie groups and let $j:R\to P$, $p:P\to L$, $r:R\to Q$ and $i:Q\to L$ be smooth homomorphisms satisfying $pj=ir$. Let $\chi:P\to\mathbb C^\times$ be a smooth character. Let $U,V$ be complex vector spaces with Lie algebra representations $\tau$ of $\mathfrak l_{\mathbb C}$ and $\eta$ of $\mathfrak q_{\mathbb C}$. Suppose that a complex-linear map $F:U\to V$ satisfies
$$
F\bigl(\tau(1\otimes di(Y))u\bigr)
=\eta(1\otimes Y)F(u)
\qquad(Y\in\operatorname{Lie}(Q),\ u\in U).
$$
Then, for every $X\in\mathfrak r_{\mathbb C}$ and $u\in U$,
$$
F\bigl(N(p,\chi,\tau)(dj_{\mathbb C}X)u\bigr)
=N(r,\chi\circ j,\eta)(X)F(u).
$$

In particular, fix identifications $J\simeq A\sqcup D$ and $D\simeq B\sqcup C$ of finite ordered sets. Let $P\subseteq\mathrm{GL}(\mathbb R^J)$ preserve $\mathbb R^A$, let $R\subseteq P$ preserve $\mathbb R^A\subseteq\mathbb R^A\oplus\mathbb R^B$, let $L$ be the original block-diagonal Levi of $P$, and let $L_f$ be the original three-block Levi of $R$. Put $Q=R\cap L$. The original retractions give a commutative square as above and a retraction $q:Q\to L_f$. Let $\chi_P$ and $\psi_Q$ be the canonical normalized parameter characters of $P$ and $Q$, with arbitrary complex parameters. Their product in stages is the canonical fine character
$$
\chi_R=(\chi_P\circ j)(\psi_Q\circ r).
$$
If $\sigma$ is a representation of $(\operatorname{Lie}L_f)_{\mathbb C}$ and $F$ satisfies the displayed evaluation identity with $\eta=N(q,\psi_Q,\sigma)$, then
$$
F\bigl(N(p,\chi_P,\tau)(dj_{\mathbb C}X)u\bigr)
=N(qr,\chi_R,\sigma)(X)F(u)
\qquad(X\in\mathfrak r_{\mathbb C},\ u\in U).
$$
For the original inclusions of $R$ and $K=\mathrm O(\mathbb R^J)$, their tangent images span the original ambient Lie algebra:
$$
d\iota_R(\operatorname{Lie}R)+d\iota_K(\operatorname{Lie}K)
=\operatorname{Lie}(\mathrm{GL}(\mathbb R^J)).
$$
Empty blocks and all orthogonal components are included. No topology is required on the coefficient spaces.

**Proof.** The chain rule gives $dp\,dj=di\,dr$ and $d(\chi\circ j)=d\chi\,dj$. For $Y\in\operatorname{Lie}(R)$, the assumed identity and linearity of $F$ therefore give
$$
\begin{aligned}
F\bigl(N(p,\chi,\tau)(1\otimes dj(Y))u\bigr)
&=\eta(1\otimes dr(Y))F(u)+d(\chi\circ j)(Y)F(u)\\
&=N(r,\chi\circ j,\eta)(1\otimes Y)F(u).
\end{aligned}
$$
Complex linearity extends this identity to $\mathfrak r_{\mathbb C}$.

For the original matrix subgroups, the commutative square is the identity of the original outer Levi retraction with its restriction through $Q$. The inclusion $Q\to L$ is smooth for the original atlases. Apply the first assertion and the proved transitivity identity
$$
N(r,\chi_P\circ j,N(q,\psi_Q,\sigma))
=N(qr,(\chi_P\circ j)(\psi_Q\circ r),\sigma).
$$
The proved canonical character factorization identifies the character with $\chi_R$.

Finally, apply the weighted parabolic–skew decomposition with weights $2,1,0$ on $A,B,C$. The original flag-parabolic Lie algebra identification retains the differential of its ambient inclusion. The same holds for the original orthogonal Lie algebra identification. Thus the matrix decomposition gives the asserted tangent sum for the original nested subgroup. For an empty index set, the tangent algebra is zero. $\square$

**Scope.** The intermediate evaluation identity is an explicit defining property of an induced action, not a new external assumption. The theorem supplies the parabolic coefficient identity required by the existing ambient-action comparison. The intermediate tangent sum and normalized intermediate action are now established in [the original intermediate Levi action](../03_bottom_layer/nested_levi_action.md). Comparison of the complete iterated and direct ambient actions and finite generation remain outstanding. The two authorized external assumptions are unchanged; cohomological induction remains excluded.
