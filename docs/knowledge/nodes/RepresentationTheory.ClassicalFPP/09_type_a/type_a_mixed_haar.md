---
id: classical_fpp.type_a_mixed_haar
title: Original general linear two-block mixed Haar pairing
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.compact_tangent_split
- classical_fpp.type_a_adjoint_trace
- classical_fpp.type_a_block_normalization
source:
  spans:
  - artifact: proof-classicalfpp-typeatwoblockoppositehaar
    locator: line 61, ClassicalFPP.MatrixNormalization.exists_typeATwoBlock_oppositeParameterHaar
lean:
  repository: fpp
  modules:
  - ClassicalFPP.TypeATwoBlockTangentSplit
  - ClassicalFPP.OriginalMixedSplitHaar
  - ClassicalFPP.TypeATwoBlockHaar
  - ClassicalFPP.TypeATwoBlockOppositeHaar
  declarations:
  - ClassicalFPP.MatrixNormalization.exists_typeATwoBlockTangentSplit
  - ClassicalFPP.CompactSections.exists_invariantHaarPairing_of_original_mixed_split
  - ClassicalFPP.MatrixNormalization.exists_typeATwoBlock_mixedHaar
  - ClassicalFPP.MatrixNormalization.exists_typeATwoBlock_oppositeParameterHaar
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Original general linear two-block mixed Haar pairing

**Theorem.** Let $A,D$ be finite ordered sets, and fix $j\in A\sqcup D$. Put $G=\mathrm{GL}(\mathbb R^A\oplus\mathbb R^D)$, let $P$ preserve $\mathbb R^A$, let $K=\mathrm O(\mathbb R^A\oplus\mathbb R^D)$, and put $C=P\cap K$. Give these groups the original matrix parabolic and full orthogonal Cayley atlases. Write $\mathfrak g,\mathfrak p,\mathfrak k$ for their real tangent Lie algebras and $d_P:\mathfrak p\to\mathfrak g$, $d_K:\mathfrak k\to\mathfrak g$ for the differentials of the inclusions.

Let $V$ be an arbitrary complex vector space, let $\rho:C\to\mathrm{GL}(V)$ be a representation, and let $b$ be a Hermitian sesquilinear form on $V$, conjugate-linear in the first variable. Let $S$ be the smooth $K$-finite part of
$$
\{f:K\to V:f(ck)=\rho(c)f(k)\text{ for all }c\in C,\ k\in K\},
$$
with right translation $\pi(k)f(x)=f(xk)$ and its differential $d\pi$. Here smoothness on each finite-dimensional orbit span is understood in its canonical finite-dimensional topology.

For $r=1,2$, let $\alpha_r:\mathfrak g_{\mathbb C}\to\operatorname{End}_{\mathbb C}(S)$ be a complex Lie algebra action, and let $D_r:\mathfrak p\to\operatorname{End}_{\mathbb C}(V)$ be a map. Suppose that, for every $k\in K$, $X\in\mathfrak g_{\mathbb C}$, $Z\in\mathfrak k$, $Y\in\mathfrak p$, $f\in S$, and $v,w\in V$,
$$
\pi(k)\alpha_r(X)f=\alpha_r(\operatorname{Ad}(k)X)\pi(k)f,\qquad
\alpha_r(d_KZ)=d\pi(Z),\qquad
(\alpha_r(d_PY)f)(1)=D_r(Y)f(1),
$$
where real tangent vectors are included in their complexifications, and
$$
b(D_1(Y)v,w)+b(v,D_2(Y)w)
=\operatorname{tr}(\operatorname{ad}_{\mathfrak p}Y)b(v,w).
$$
Then, for a left Haar measure $\mu$ on $K$, the form
$$
H(f,h)=\int_K b(f(k),h(k))\,d\mu(k)
$$
is Hermitian and $K$-invariant, and satisfies
$$
H(\alpha_1(X)f,h)+H(f,\alpha_2(X)h)=0
\quad(X\in\mathfrak g,\ f,h\in S).
$$

In particular, let $L$ be the original block-diagonal Levi subgroup, let $p:P\to L$ be the actual Levi retraction, and define
$$
\ell(g)=(\log|\det g_{AA}|,\log|\det g_{DD}|),\qquad
\kappa(g)=\Delta_P(g)^{1/2},\qquad
\chi_\nu(g)=\kappa(g)\exp(\nu(\ell(g)))
$$
for $\nu\in\operatorname{Hom}_{\mathbb R}(\mathbb R^2,\mathbb C)$. The modular convention is $(R_g)_*\mu_P=\Delta_P(g)\mu_P$ for a left Haar measure $\mu_P$ on $P$, where $R_g(h)=hg$. Let $\sigma:\operatorname{Lie}(L)_{\mathbb C}\to\operatorname{End}_{\mathbb C}(V)$ be a Lie algebra representation whose real action preserves $b$. For $Y\in\mathfrak p$, put
$$
D_\nu(Y)=\sigma(dp(Y))+d\chi_\nu(Y)\operatorname{id}_V.
$$
The preceding conclusion holds with $D_1=D_\nu$ and $D_2=D_{-\overline\nu}$. No topology or finite-dimensionality is imposed on $V$.

**Proof.** Transport all six block maps from the preceding splitting theorem through the original general linear, parabolic and full orthogonal tangent equivalences. Each equivalence preserves the differential of the original matrix inclusion. Hence the four splitting identities and the zero compressed bracket hold on the original tangent algebras.

The parabolic differential is injective, since its left inverse is the transported parabolic projection. Identify $\mathfrak p$ with its image in $\mathfrak g$ and transport the projections accordingly. Both the ambient general linear and compact orthogonal adjoint traces vanish. Put $W=\operatorname{Mat}_{D,A}(\mathbb R)$, and write $r_P:\mathfrak g\to\mathfrak p$, $r_W:\mathfrak g\to W$, and $i_W:W\to\mathfrak k$ for the transported maps. For $Y=\operatorname{Ad}(k)X$, compact covariance and the tangent decomposition give
$$
(\alpha_r(X)f)(k)=D_r(r_PY)f(k)
+\bigl(d\pi(i_Wr_WY)\pi(k)f\bigr)(1).
$$
Apply the mixed compact Haar theorem with these maps and a basis of $W$. Its conclusion is precisely the asserted Hermitian and infinitesimal invariance of $H$.

For the normalized parameters, the verified differential formula gives
$$
2\operatorname{Re}d\kappa(Y)=\operatorname{tr}(\operatorname{ad}_{\mathfrak p}Y).
$$
The parameter terms for $\nu$ and $-\overline\nu$ cancel in the sesquilinear sum. The real Levi action preserves $b$, so the required mixed trace identity follows. $\square$

**Scope.** This proves the Haar pairing for actions satisfying the stated original compact covariance and parabolic evaluation identities, including the actual normalized characters and Levi retraction. The [original compact Levi and common Haar construction](type_a_common_haar.md) now construct these affine actions on an admissible compact carrier from an original Levi Harish–Chandra module, with the actual smooth compact Levi maps and empty factors permitted. Finite generation of the induced output and its identification with every classified standard module remain outstanding. The other real classical normalizations and long-intertwiner comparisons also remain outstanding. The two authorized external assumptions are unchanged.
