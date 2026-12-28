---
id: classical_fpp.type_a_adjoint_trace
title: Actual two-block parabolic adjoint trace normalization
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.type_a_block_normalization
source:
  spans:
  - artifact: proof-classicalfpp-typeablockadjointtrace
    locator: line 147, ClassicalFPP.MatrixNormalization.two_re_halfModularDifferential_eq_trace_ad
lean:
  repository: fpp
  modules:
  - ClassicalFPP.BlockTriangularTrace
  - ClassicalFPP.TypeABlockAdjointTrace
  declarations:
  - ClassicalFPP.MatrixNormalization.trace_blockTriangular_ad
  - ClassicalFPP.MatrixNormalization.trace_matrix_ad
  - ClassicalFPP.MatrixNormalization.trace_generalLinear_lie_ad
  - ClassicalFPP.MatrixNormalization.trace_typeABlock_ad
  - ClassicalFPP.MatrixNormalization.blockTraceDifferential_eq_matrix
  - ClassicalFPP.MatrixNormalization.trace_typeABlock_lie_ad
  - ClassicalFPP.MatrixNormalization.halfModularDifferential_eq_halfRoot
  - ClassicalFPP.MatrixNormalization.two_re_halfModularDifferential_eq_trace_ad
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Actual two-block parabolic adjoint trace normalization

**Theorem.** Let $A,D$ be finite ordered sets, with $p=|A|$ and $q=|D|$. Set $G=\mathrm{GL}(\mathbb R^A\oplus\mathbb R^D)$, and let $P\subseteq G$ preserve $\mathbb R^A$. Define the two original Levi projections by $r_A(g)=a$ and $r_D(g)=d$ for $g=\begin{pmatrix}a&b\\0&d\end{pmatrix}\in P$. Identify $\mathfrak g=\operatorname{Lie}(G)$ and $\mathfrak p=\operatorname{Lie}(P)$ with matrix Lie algebras through the differentials of their defining inclusions. For
$$
X=\begin{pmatrix}A_X&B_X\\0&D_X\end{pmatrix}\in\mathfrak p,
$$
one has $dr_A(X)=A_X$, $dr_D(X)=D_X$, and
$$
\operatorname{tr}(\operatorname{ad}_{\mathfrak p}X)
=q\,\operatorname{tr}A_X-p\,\operatorname{tr}D_X.
$$
For a left Haar measure $\mu$ on $P$, define $\Delta_P$ by $(R_g)_*\mu=\Delta_P(g)\mu$, where $R_g(h)=hg$. Let $\kappa=\Delta_P^{1/2}:P\to\mathbb C^\times$ be the positive half-modular character. Then
$$
d\kappa(X)=\frac{q\operatorname{tr}A_X-p\operatorname{tr}D_X}{2},
\qquad
2\operatorname{Re}d\kappa(X)=\operatorname{tr}(\operatorname{ad}_{\mathfrak p}X).
$$
Moreover, $\operatorname{tr}(\operatorname{ad}_{\mathfrak g}Y)=0$ for every $Y\in\mathfrak g$. Empty blocks are permitted. No nondegenerate Killing form is assumed.

**Proof.** Let $F$ be a field, let $I$ be finite, and let $b:I\to\Gamma$ take values in a linearly ordered set. Project the full matrix space onto the subalgebra defined by $M_{ij}=0$ whenever $b(j)<b(i)$. Cyclicity of the trace identifies its adjoint trace with the trace of the ambient commutator followed by this projection. On a matrix unit $E_{ij}$, the diagonal coefficient is $X_{ii}-X_{jj}$ if $b(i)\leq b(j)$, and is zero otherwise.

For the two-block parabolic, the contributions within each diagonal block cancel. The rectangular block contributes $q\operatorname{tr}A_X-p\operatorname{tr}D_X$. On the full matrix algebra all contributions cancel. Transport through the existing equivalence with the original tangent algebra gives the asserted Lie algebra traces. Differentiating the actual Levi retraction identifies its two block differentials with the corresponding matrix subblocks. The previously proved half-modular character differential now gives the remaining identities. $\square$

**Scope.** This proves the actual normalization for the real general linear two-block parabolic, including its centre. The [full orthogonal tangent comparison and compatible block splitting](../../RepresentationTheory.CohomologicalInduction/00_prerequisites/compact_tangent_split.md) are proved separately. Other real classical parabolics and their concrete covering identifications, the remaining hypotheses of the original compact Haar construction, the fixed Weyl comparison, Hermitian normalization, regular specialization and restricted injectivity remain outstanding. The two authorized external assumptions are unchanged.
