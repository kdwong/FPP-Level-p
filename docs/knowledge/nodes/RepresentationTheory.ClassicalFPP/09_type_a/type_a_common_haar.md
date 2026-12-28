---
id: classical_fpp.type_a_common_haar
title: Original compact Levi and common normalized general linear Haar form
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.type_a_mixed_haar
- classical_fpp.parameter_haar_duality
- classical_fpp.parameter_affine
source:
  spans:
  - artifact: proof-classicalfpp-typeatwoblockcommonhaar
    locator: line 124, ClassicalFPP.MatrixNormalization.exists_typeATwoBlock_parameterActions_commonHaar
lean:
  repository: fpp
  modules:
  - ClassicalFPP.TypeACompactLeviIntersection
  - ClassicalFPP.TypeAOrthogonalAllCharts
  - ClassicalFPP.TypeATwoBlockCompactAtlas
  - ClassicalFPP.TypeATwoBlockAdmissibility
  - ClassicalFPP.TypeATwoBlockCommonHaar
  declarations:
  - ClassicalFPP.MatrixNormalization.parabolicCompactLeviEquiv
  - ClassicalFPP.MatrixNormalization.parabolicCompactLeviEquiv_retraction
  - ClassicalFPP.MatrixNormalization.parabolicCompactLeviEquiv_compact
  - ClassicalFPP.MatrixNormalization.orthogonalChartedSpaceAll
  - ClassicalFPP.MatrixNormalization.lieGroup_orthogonalAll
  - ClassicalFPP.MatrixNormalization.contMDiff_orthogonalAll_subtype
  - ClassicalFPP.MatrixNormalization.compactSpace_orthogonalAll
  - ClassicalFPP.MatrixNormalization.twoBlockLeviCompactChartedSpaceAll
  - ClassicalFPP.MatrixNormalization.lieGroup_twoBlockLeviCompactAll
  - ClassicalFPP.MatrixNormalization.compactSpace_twoBlockLeviCompactAll
  - ClassicalFPP.MatrixNormalization.twoBlockParabolicCompactChartedSpace
  - ClassicalFPP.MatrixNormalization.lieGroup_twoBlockParabolicCompact
  - ClassicalFPP.MatrixNormalization.compactSpace_twoBlockParabolicCompact
  - ClassicalFPP.MatrixNormalization.contMDiff_twoBlockCompactMaps
  - ClassicalFPP.CompactSections.isAdmissible_compactCoinduced_of_equiv
  - ClassicalFPP.MatrixNormalization.isAdmissible_typeATwoBlockCompactInduction
  - ClassicalFPP.MatrixNormalization.exists_typeATwoBlock_parameterActions_commonHaar
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Original compact Levi and common normalized general linear Haar form

**Theorem.** Let $A,D$ be finite ordered sets, and fix $j\in A\sqcup D$. Put $G=\mathrm{GL}(\mathbb R^A\oplus\mathbb R^D)$, let $P$ preserve $\mathbb R^A$, let $L$ be its block-diagonal Levi subgroup, and let $K=\mathrm O(\mathbb R^A\oplus\mathbb R^D)$. Put $C=P\cap K$ and $M=K\cap L$. The identity on ambient matrices defines a topological group isomorphism $i:C\to M$. For the actual Levi retraction $p:P\to L$ and the inclusions $k:M\to L$, $c_P:C\to P$, $c_K:C\to K$, and $m_K:M\to K$,
$$
p\circ c_P=k\circ i,\qquad m_K\circ i=c_K.
$$
Give $M$ the original product orthogonal atlas, and give $C$ the atlas transported by $i$. These groups are compact Lie groups, and $i$, $k$, and the ambient inclusion $C\to G$ are smooth. The compact Levi is the original product $\mathrm O(\mathbb R^A)\times\mathrm O(\mathbb R^D)$. Either block may be empty; its orthogonal factor then has the unique zero-dimensional atlas.

Let $V$ be a Harish-Chandra $(\operatorname{Lie}(L)_{\mathbb C},M)$-module, with actions $\sigma$ and $\rho$, and let $b$ be an invariant Hermitian form on $V$, conjugate-linear in the first variable. No finite-dimensionality or topology is imposed on $V$. Let $S$ be the smooth $K$-finite part of the functions $f:K\to V$ satisfying $f(c_K(c)x)=\rho(i(c))f(x)$ for every $c\in C$ and $x\in K$, and write $\pi$ for right translation on $S$.

The compact representation $\pi$ is admissible.

For $\nu\in\operatorname{Hom}_{\mathbb R}(\mathbb R^2,\mathbb C)$, define
$$
\ell(g)=(\log|\det g_{AA}|,\log|\det g_{DD}|),\qquad
\chi_\nu(g)=\Delta_P(g)^{1/2}\exp(\nu(\ell(g))),
$$
$$
\delta_\nu(Y)=\sigma(dp(Y))+d\chi_\nu(Y)\operatorname{id}_V
\quad(Y\in\operatorname{Lie}(P)).
$$
Use the convention $(R_g)_*\mu_P=\Delta_P(g)\mu_P$ for a left Haar measure $\mu_P$ on $P$, where $R_g(h)=hg$.

There exist complex Lie algebra actions $\alpha_\nu:\operatorname{Lie}(G)_{\mathbb C}\to\operatorname{End}_{\mathbb C}(S)$ for all $\nu$, satisfying
$$
\pi(k)\alpha_\nu(X)f=\alpha_\nu(\operatorname{Ad}(k)X)\pi(k)f,\qquad
\alpha_\nu(d_KZ)=d\pi(Z),\qquad
(\alpha_\nu(d_PY)f)(1)=\delta_\nu(Y)f(1).
$$
Here $d_P,d_K$ are the differentials of the original inclusions, real tangent vectors are included in their complexifications, and the identities hold for every $k\in K$, $X\in\operatorname{Lie}(G)_{\mathbb C}$, $Z\in\operatorname{Lie}(K)$, $Y\in\operatorname{Lie}(P)$, and $f\in S$.

The actions depend affinely on every complex parameter line: for all $\nu,\eta$, $z\in\mathbb C$, and $X\in\operatorname{Lie}(G)_{\mathbb C}$,
$$
\alpha_{\nu+z\eta}(X)=\alpha_\nu(X)+z\bigl(\alpha_{\nu+\eta}(X)-\alpha_\nu(X)\bigr).
$$

One Hermitian form, independent of $\nu$, is given by
$$
H(f,h)=\int_K b(f(k),h(k))\,d\mu(k),
$$
where $\mu$ is the fixed left Haar measure on $K$. This form is $K$-invariant and satisfies
$$
H(\alpha_\nu(X)f,h)+H(f,\alpha_{-\overline\nu}(X)h)=0
\quad(X\in\operatorname{Lie}(G),\ f,h\in S).
$$
If $b$ is positive definite, then $H$ is positive definite. Consequently, if $b$ is positive definite and $\nu=-\overline\nu$, the compact action and the real infinitesimal action preserve the positive definite Hermitian form $H$.

**Proof.** The equality $P\cap K=L\cap K$ gives $i$ and its inverse by the identity on ambient matrices. The Levi retraction is the identity on $L$, so both displayed group diagrams commute. Transport the original product orthogonal atlas to $M$ and then to $C$. If an index set is empty, both its orthogonal group and its skew-matrix tangent space are singletons; the discrete atlas is a smooth zero-dimensional Lie group atlas. This supplies the same construction without chosen coordinates in either block. Compactness follows from compactness of the two orthogonal factors. The displayed homomorphisms are continuous, hence smooth between these finite-dimensional real Lie groups.

The two-block weights are antitone in the ordered sum, so the existing original parabolic–orthogonal tangent-sum theorem gives the spanning condition for the action-existence theorem with $B=P$. The actual identity homomorphism of $G$ has injective differential, the compact Levi diagram commutes, and $\ell$ is trivial on $C$. Apply the original affine normalized action-existence theorem. Its conclusions give the three asserted action identities and affine dependence on every complex parameter line.

For every smooth finite-dimensional $K$-representation $\tau$, Frobenius reciprocity and the compact inclusion diagram give an injection
$$
\operatorname{Hom}_K(\tau,S)\longrightarrow
\operatorname{Hom}_M(\tau|_M,V).
$$
Restriction to $M$ is smooth. The finite-multiplicity theorem for finite-dimensional smooth sources makes the right-hand space finite dimensional, since $\rho$ is admissible. Hence $\pi$ is admissible.

Form $H$ using the Haar integral. For each $\nu$, the verified opposite-parameter Haar theorem applies to the two constructed actions. Its form equals $H$, since both forms are given by the same integral. This proves mixed infinitesimal invariance for all parameters. If $b$ is positive definite, every nonzero section has a nonzero value; continuity of its scalar self-pairing and positivity of Haar measure on nonempty open sets imply $\operatorname{Re}H(f,f)>0$ for $f\ne0$. The final assertion follows by substituting $\nu=-\overline\nu$. $\square$

**Scope.** The actions are constructed from the original Levi Harish-Chandra module and the actual compact Levi inclusion; their covariance and evaluation identities are conclusions. Admissibility is proved for this same original compact carrier. The [evaluation and sign theorem](type_a_evaluation.md) now proves surjective evaluation, nonvanishing for nonzero coefficients, and detection of both inducing signs on this same compact space. Finite generation of the induced actions and their identification with every classified standard module remain outstanding, as do the other real classical groups and the long-intertwiner comparisons. The [functoriality theorem](type_a_functoriality.md) proves uniqueness of the action family, pointwise functoriality for all parameters, faithfulness and preservation of surjections. The two authorized external assumptions are unchanged.
