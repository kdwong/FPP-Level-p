---
id: classical_fpp.spin_genuine_norms
title: Genuine compact Spin weights and shifted-norm bounds
kind: theorem
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.spin_cover_smooth
- classical_fpp.spin_highest_weights
source:
  spans:
  - artifact: proof-classicalfpp-spinhighestdominance
    locator: line 80, ClassicalFPP.SpinClifford.genuine_typeB_norm_lower_bound
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SpinWeightNorm
  - ClassicalFPP.OrthogonalHighestDominance
  - ClassicalFPP.SpinGenuineWeights
  - ClassicalFPP.SpinHighestDominance
  declarations:
  - ClassicalFPP.SpinClifford.IsCompactSpinSmooth
  - ClassicalFPP.SpinClifford.HasCompactSpinHighestWeight
  - ClassicalFPP.SpinClifford.genuine_compact_plane_weight
  - ClassicalFPP.SpinClifford.genuine_paired_highestWeight_lattice
  - ClassicalFPP.SpinClifford.compact_highestWeight_long_dominance
  - ClassicalFPP.SpinClifford.compact_highestWeight_short_nonneg
  - ClassicalFPP.SpinClifford.genuine_typeD_norm_lower_bound
  - ClassicalFPP.SpinClifford.genuine_typeB_norm_lower_bound
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Genuine compact Spin weights and shifted-norm bounds

**Theorem.** Let $N\ge1$, put $r=\lfloor N/2\rfloor$, and let $K=\operatorname{Spin}(N)$ be the compact Spin group for the quadratic form $-\sum_{j=1}^N x_j^2$. Let $V$ be a finite-dimensional complex vector space and let $\pi$ be a smooth representation of $K$ on $V$. Suppose that $\pi$ is genuine, meaning $\pi(-1)=-\operatorname{id}_V$.

Choose oriented consecutive coordinate planes. Let $\gamma_i(t)$ be the lift, based at the identity, of rotation through angle $t$ in the $i$-th plane, and put $J_i=\gamma_i'(0)$ and $H_i=iJ_i$ in the complexified Lie algebra. Every eigenvalue of $i\,d\pi(J_i)$ is an odd half-integer. A highest weight $\mu=(\mu_1,\ldots,\mu_r)\in\mathbb C^r$ means that a nonzero joint eigenvector with these eigenvalues is annihilated by every positive-root operator. Every such highest weight is real and satisfies

$$2\mu_i\in2\mathbb Z+1\qquad(1\le i\le r).$$

The positive roots are $\epsilon_i\pm\epsilon_j$ for $i<j$, together with $\epsilon_i$ when $N$ is odd. Here $\epsilon_i(H_j)=\delta_{ij}$. The highest-weight vector itself gives

$$\mu_i\ge|\mu_j|\quad(i<j),\qquad
\mu_i\ge0\quad\text{if }N\text{ is odd}.$$

Let $\rho_c$ be half the sum of these positive roots. Thus, with empty vectors understood when $r=0$,

$$2\rho_c=
\begin{cases}
(2r-1,2r-3,\ldots,1),&N\text{ odd},\\
(2r-2,2r-4,\ldots,0),&N\text{ even}.
\end{cases}$$

For the Euclidean norm on $\mathbb R^r$,

$$\|\mu+2\rho_c\|^2\ge
\left\|\left(\tfrac12,\ldots,\tfrac12\right)+2\rho_c\right\|^2.$$

**Proof.** The actual lifted coordinate rotation has period $4\pi$ and reaches $-1$ at $2\pi$. For a plane eigenvalue $\lambda$, the one-parameter action on its eigenvector is $e^{-it\lambda}$. Hence $e^{-4\pi i\lambda}=1$ and $e^{-2\pi i\lambda}=-1$, so $\lambda\in\mathbb Z+\tfrac12$. The identified Cartan differential gives the same conclusion for every highest-weight coordinate.

For a long positive root, the existing orthogonal $\mathfrak{sl}_2$ triple has Cartan element $H_i-H_j$ or $H_i+H_j$. The given vector is a highest-weight vector for this triple. Its Cartan eigenvalue is a nonnegative integer by finite-dimensional $\mathfrak{sl}_2$ theory. These two triples give $\mu_i\ge\mu_j$ and $\mu_i\ge-\mu_j$. In odd dimension, the coordinate-pairing involution has a fixed coordinate. The corresponding short-root triple has Cartan element $2H_i$, giving $\mu_i\ge0$.

The pair $\epsilon_i-\epsilon_j$, $\epsilon_i+\epsilon_j$ contributes $2\epsilon_i$ to the positive-root sum. There are $r-i$ indices $j>i$, and type $B$ contributes the additional root $\epsilon_i$. This gives the displayed coordinates of $2\rho_c$.

Put $\delta_i=(2\rho_c)_i$. Odd half-integrality gives $|\mu_i|\ge\tfrac12$. Every $\delta_i$ is nonnegative. In type $B$ every $\mu_i$ is nonnegative; in type $D$ the only possibly negative coordinate is the last, whose shift is zero. Consequently,

$$(\mu_i+\delta_i)^2=(|\mu_i|+\delta_i)^2
\ge(\tfrac12+\delta_i)^2.$$

Summing proves the norm bound. $\square$

**Scope.** These are bounds for actual highest weights of arbitrary finite-dimensional genuine compact Spin representations. Dominance is proved from the original highest vector. The branching constraint at the isotropic two-plane end, its occurrence and multiplicity assertions, and the principal-series differential comparison remain separate.
