---
id: classical_fpp.orthogonal_isotropic_stabilizer
title: The isotropic-plane compact stabilizer and its covered diagonal rotation
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.spin_cover_smooth
source:
  spans:
  - artifact: proof-classicalfpp-orthogonaltwoplanecircle
    locator: line 128, ClassicalFPP.OrthogonalIsotropicGraph.coveredDiagonalCircle_second
lean:
  repository: fpp
  modules:
  - ClassicalFPP.OrthogonalIsotropicGraph
  - ClassicalFPP.OrthogonalCompactForm
  - ClassicalFPP.OrthogonalIsotropicStabilizer
  - ClassicalFPP.OrthogonalTwoPlaneCircle
  declarations:
  - ClassicalFPP.OrthogonalIsotropicGraph.isotropicGraph_isotropic
  - ClassicalFPP.OrthogonalIsotropicGraph.isotropicGraph_finrank
  - ClassicalFPP.OrthogonalIsotropicGraph.compactAction_preserves_signatureForm
  - ClassicalFPP.OrthogonalIsotropicGraph.compactInclusion_injective
  - ClassicalFPP.OrthogonalIsotropicGraph.mem_range_compactInclusion_iff
  - ClassicalFPP.OrthogonalIsotropicGraph.reindexedCompactInclusion_rotation
  - ClassicalFPP.OrthogonalIsotropicGraph.coveredCompactStabilizer_mem_iff
  - ClassicalFPP.OrthogonalIsotropicGraph.coveredDiagonalCircle_add
  - ClassicalFPP.OrthogonalIsotropicGraph.coveredDiagonalCircle_four_pi
  - ClassicalFPP.OrthogonalIsotropicGraph.coveredDiagonalCircle_second
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The isotropic-plane compact stabilizer and its covered diagonal rotation

**Theorem.** Let $T$ and $J$ be finite sets. On

$$E=\mathbb R^T\oplus\mathbb R^T\oplus\mathbb R^J$$

put $Q(x,y,z)=\sum_{a\in T}x_a^2-\sum_{a\in T}y_a^2-\sum_{a\in J}z_a^2$, and let $W=\{(u,u,0):u\in\mathbb R^T\}$. For a finite set $S$, write $\operatorname{SO}(S)$ for the determinant-one real orthogonal matrices on $\mathbb R^S$. The group

$$K=\operatorname{SO}(T)\times\operatorname{SO}(T\sqcup J)$$

acts on $E$ by its indicated blocks and preserves $Q$. The subspace $W$ is totally isotropic and has dimension $|T|$. For every $(A,B)\in K$,

$$ (A,B)W\subseteq W
\quad\Longleftrightarrow\quad
B=\operatorname{diag}(A,R)\quad\text{for a unique }R\in\operatorname{SO}(J).$$

Consequently the compact stabilizer is the image of the injective homomorphism

$$\iota:\operatorname{SO}(T)\times\operatorname{SO}(J)\longrightarrow K,
\qquad (A,R)\longmapsto(A,\operatorname{diag}(A,R)).$$

Now let $T=\{0,1\}$, let $n\ge1$, put $N=\{0,\ldots,n\}$ and $J=\{j\in\mathbb N:j<n-1\}$, and fix an ordered bijection $e:T\sqcup J\simeq N$. Use $e$ to identify the negative coordinates with $\mathbb R^N$. Let $K_0$ and $L$ be topological groups with central double covering homomorphisms

$$p_0:K_0\longrightarrow\operatorname{SO}(T),\qquad
p_1:L\longrightarrow\operatorname{SO}(N).$$

Here a central double covering homomorphism is a surjective group homomorphism which is a covering map and whose kernel consists of the identity and a nonidentity central involution.

Let $M\subseteq K_0\times L$ be the inverse image of the preceding compact stabilizer under $p_0\times p_1$. Define

$$r(t)=\begin{pmatrix}\cos t&\sin t\\-\sin t&\cos t\end{pmatrix}.$$

Let $\gamma_0$ and $\gamma_1$ be the continuous lifts, based at the identity, of $r(t)$ and of $\operatorname{diag}(r(t),1)$ in the ordered negative coordinates. Then

$$\gamma(t)=(\gamma_0(t),\gamma_1(t))\in M,\qquad
\gamma(s+t)=\gamma(s)\gamma(t),\qquad
\gamma(0)=\gamma(4\pi)=1.$$

The second projection of $\gamma$ is exactly the prescribed lifted negative-plane rotation $\gamma_1$. The whole residual special orthogonal factor remains in $M$; no connectedness assumption on $M$ is imposed.

**Proof.** The map $u\mapsto(u,u,0)$ is injective and its image is $W$. Substitution gives $Q|_W=0$ and $\dim W=|T|$. Orthogonality preserves the positive and negative sums of squares separately, so $K$ preserves $Q$.

Write $B$ in blocks relative to $T\sqcup J$. Preservation of $W$ gives $B_{11}=A$ and $B_{21}=0$. The upper right block of $B^tB=1$ is therefore $A^tB_{12}=0$. Since $AA^t=1$, it follows that $B_{12}=0$. The remaining diagonal block $R=B_{22}$ is orthogonal, and $\det B=\det A=1$ gives $\det R=1$. Conversely, $(A,\operatorname{diag}(A,R))(u,u,0)=(Au,Au,0)$. The block entries give uniqueness of $R$ and injectivity of $\iota$.

The projected pair of lifted rotations is $\iota(r(t),1)$, after the prescribed relabelling by $e$. Hence the pair belongs to $M$. The existing uniqueness of based lifts gives the addition law, and each lifted rotation has period $4\pi$. The second projection is the original second component by definition. $\square$

**Scope.** This identifies the orthogonal compact stabilizer and the continuous periodic one-parameter subgroup of its inverse image under the original two covers. Identification with the paper's inducing compact group, including its central quotient and smooth Lie structure, remains required. The original discrete-series generators, compact occurrence and multiplicity, and normalized principal-series differential and fixed Weyl comparison also remain outstanding.
