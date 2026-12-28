---
id: classical_fpp.compact_tangent_split
title: Full orthogonal tangent coordinates and the two-block compact splitting
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.type_a_adjoint_trace
source:
  spans:
  - artifact: proof-classicalfpp-twoblockcompactsplit
    locator: line 98, ClassicalFPP.MatrixNormalization.exists_twoBlockParabolicCompactSplit
lean:
  repository: fpp
  modules:
  - ClassicalFPP.OrthogonalAdjointTrace
  - ClassicalFPP.TypeAOrthogonalTangent
  - ClassicalFPP.TwoBlockCompactSplit
  declarations:
  - ClassicalFPP.MatrixNormalization.trace_orthogonal_ad
  - ClassicalFPP.MatrixNormalization.exists_typeAOrthogonal_matrixLieEquiv
  - ClassicalFPP.MatrixNormalization.trace_typeAOrthogonal_lie_ad
  - ClassicalFPP.MatrixNormalization.exists_twoBlockParabolicCompactSplit
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Full orthogonal tangent coordinates and the two-block compact splitting

**Theorem.** Let $A,D$ be finite ordered sets and fix $j\in A\sqcup D$. Let $G=\mathrm{GL}(\mathbb R^A\oplus\mathbb R^D)$, let $P$ preserve $\mathbb R^A$, and let $K$ be the full orthogonal subgroup. Use the atlas obtained by translating the Cayley parametrization $X\mapsto(1+X)(1-X)^{-1}$ on skew matrices and using the coordinate reflection at $j$ on the other determinant coset. The differential of the original inclusion $K\to G$ induces a Lie algebra isomorphism
$$
\operatorname{Lie}(K)\simeq
\mathfrak k:=\{X:X^{\mathsf T}=-X\},
$$
and $\operatorname{tr}(\operatorname{ad}_{\operatorname{Lie}(K)}X)=0$ for every $X\in\operatorname{Lie}(K)$.

For a finite set $T$, write $\mathfrak{so}(T)=\{M\in\operatorname{Mat}_T(\mathbb R):M^{\mathsf T}=-M\}$. In the matrix Lie algebras, put
$$
\mathfrak g=\operatorname{Mat}_{A\sqcup D}(\mathbb R),\quad
\mathfrak p=\left\{\begin{pmatrix}a&b\\0&d\end{pmatrix}\right\},\quad
N=\mathfrak{so}(A)\times\mathfrak{so}(D),\quad
W=\operatorname{Mat}_{D,A}(\mathbb R),
$$
Define $i_N:N\to\mathfrak k$, $i_W:W\to\mathfrak k$, $r_P:\mathfrak g\to\mathfrak p$ and $r_W:\mathfrak g\to W$ by
$$
i_N(a,d)=\begin{pmatrix}a&0\\0&d\end{pmatrix},\qquad
i_W(C)=\begin{pmatrix}0&-C^{\mathsf T}\\ C&0\end{pmatrix},
$$
$$
r_P\begin{pmatrix}a&b\\ c&d\end{pmatrix}
=\begin{pmatrix}a&b+c^{\mathsf T}\\0&d\end{pmatrix},\qquad
r_W\begin{pmatrix}a&b\\ c&d\end{pmatrix}=c.
$$
Define $r_N:\mathfrak k\to N$ and $s_W:\mathfrak k\to W$ by $r_N(X)=(X_{AA},X_{DD})$ and $s_W(X)=X_{DA}$. Let $\iota_P,\iota_K$ be the matrix inclusions. All six maps are linear, and
$$
\iota_Pr_P+\iota_Ki_Wr_W=\operatorname{id}_{\mathfrak g},\qquad
i_Nr_N+i_Ws_W=\operatorname{id}_{\mathfrak k},
$$
$$
r_P\iota_P=\operatorname{id}_{\mathfrak p},\qquad
r_W\iota_K=s_W,\qquad
r_N\operatorname{ad}_{\mathfrak k}(i_WC)i_N=0\quad(C\in W).
$$
The matrix splitting permits empty blocks.

**Proof.** Over any field of characteristic zero, the projection $M\mapsto(M-M^{\mathsf T})/2$ retracts the full matrix space onto its skew-symmetric Lie subalgebra. Cyclicity of trace expresses the adjoint trace on this subalgebra as the trace of the ambient commutator followed by that projection. Every diagonal coefficient on the matrix-unit basis is zero, since a skew-symmetric matrix has zero diagonal.

The original inclusion from the special orthogonal group into the full orthogonal group is smooth and has trivial kernel. Its differential is therefore injective. Both original atlases have the same finite-dimensional tangent space, so the differential is bijective. Compose its inverse with the existing special orthogonal tangent isomorphism. The derivative of the inverse Cayley chart at zero is $X\mapsto2X$; the chain rule therefore retains this normalization and identifies the resulting isomorphism with the differential of the original full orthogonal matrix inclusion. Trace invariance under conjugacy gives the asserted compact adjoint trace.

The first four splitting identities follow by inspecting the four matrix blocks. A commutator between an off-diagonal block matrix $i_WC$ and a block-diagonal matrix $i_N(a,d)$ has zero diagonal blocks; hence its image under $r_N$ is zero. $\square$

**Scope.** The full orthogonal group and its original matrix differential are retained. The [original tangent splitting and mixed Haar pairing](../../RepresentationTheory.ClassicalFPP/09_type_a/type_a_mixed_haar.md) are proved separately, including the actual Levi retraction and normalized characters, for actions satisfying the stated original covariance and evaluation identities. The [original compact Levi and common Haar construction](../../RepresentationTheory.ClassicalFPP/09_type_a/type_a_common_haar.md) now give the actual smooth compact Levi maps and construct the affine normalized actions on an admissible compact carrier from an original Levi Harish–Chandra module. Finite generation of the induced output, its classified standard-module comparison, the other real classical normalizations, and the long-intertwiner comparisons remain outstanding. The two authorized external assumptions are unchanged.
