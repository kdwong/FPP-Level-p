---
id: classical_fpp.spin_first_plane_bounds
title: The first compact plane spectrum and inducing-fibre detection
kind: theorem
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.spin_genuine_norms
- classical_fpp.spin_cover_smooth
source:
  spans:
  - artifact: proof-classicalfpp-spinhighestabsoluteplanebound
    locator: line 44, ClassicalFPP.SpinClifford.compact_circle_abs_weight_inequality_of_intertwiner
lean:
  repository: fpp
  modules:
  - ClassicalFPP.OrthogonalHighestSpectralBound
  - ClassicalFPP.OrthogonalHighestFirstWeight
  - ClassicalFPP.EigenvalueOccurrence
  - ClassicalFPP.EigenvalueAbsoluteOccurrence
  - ClassicalFPP.SpinHighestPlaneBound
  - ClassicalFPP.SpinPlaneReversal
  - ClassicalFPP.SpinHighestAbsolutePlaneBound
  declarations:
  - ClassicalFPP.orthogonal_highest_diagonal_weight_upper
  - ClassicalFPP.paired_highestWeight_first_upper
  - ClassicalFPP.exists_eigenvector_not_killed
  - ClassicalFPP.SpinClifford.compact_plane_eigenspaces_span
  - ClassicalFPP.SpinClifford.compact_first_plane_weight_upper
  - ClassicalFPP.SpinClifford.exists_compact_plane_reverser
  - ClassicalFPP.SpinClifford.compact_plane_hasEigenvalue_neg
  - ClassicalFPP.SpinClifford.compact_first_plane_abs_re_upper
  - ClassicalFPP.SpinClifford.compact_circle_abs_weight_inequality_of_intertwiner
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The first compact plane spectrum and inducing-fibre detection

**Theorem.** Let $N\ge3$, let $K=\operatorname{Spin}(N)$, and let $\pi$ be a smooth irreducible representation on a finite-dimensional complex vector space $V$. Put $r=\lfloor N/2\rfloor$. Choose lifted consecutive plane rotations $\gamma_i$ and put $H_i=i\gamma_i'(0)$. The positive roots are $\epsilon_i\pm\epsilon_j$ for $i<j$, together with $\epsilon_i$ when $N$ is odd, where $\epsilon_i(H_j)=\delta_{ij}$. Let $\mu$ be a highest weight for this order, let $J_1=\gamma_1'(0)$, and put

$$T=i\,d\pi(J_1),\qquad M=\operatorname{Re}\mu_1.$$

The eigenspaces of $T$ span $V$, its spectrum is invariant under negation, and every eigenvalue $\lambda$ satisfies

$$|\operatorname{Re}\lambda|\le M.$$

Let $W$ be any complex vector space, let $D\in\operatorname{End}_{\mathbb C}(W)$, let $0\ne\phi:V\to W$ be complex linear, and let $t,k\in\mathbb R$. Suppose that

$$D\phi=\phi T+t\phi,\qquad
D w=\eta w,\ w\ne0\ \Longrightarrow\ |\operatorname{Re}\eta|\ge k.$$

Then

$$k\le |t|+M.$$

**Proof.** The first Cartan direction is dominant: every positive root has nonnegative value on it. By the Poincaré–Birkhoff–Witt theorem and irreducibility, negative-root operators generate $V$ from its highest vector. These operators cannot increase the real part of the first Cartan eigenvalue. Thus $\operatorname{Re}\lambda\le M$.

Flip one axis of the first plane and one complementary axis. This gives a special orthogonal element reversing the full plane rotation. Lifting conjugation through the identity gives an actual element of the covering group with the same property. Differentiation shows that its action carries a $\lambda$-eigenvector to a $-\lambda$-eigenvector. This proves the absolute bound.

The lifted rotation has period $4\pi$, so its infinitesimal generator has eigenspaces spanning $V$. Since $\phi\ne0$, some eigenvector $v$ satisfies $\phi(v)\ne0$. If $Tv=\lambda v$, then

$$D\phi(v)=(\lambda+t)\phi(v).$$

Consequently,

$$k\le|\operatorname{Re}\lambda+t|
\le|\operatorname{Re}\lambda|+|t|
\le M+|t|.$$

This completes the proof. $\square$

**Scope.** The nonzero inducing-fibre map is retained. The isotropic two-plane application additionally requires identifying the original inducing-circle operator and proving its absolute lower spectral bound. Both weight orientations are allowed.
