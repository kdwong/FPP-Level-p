---
id: classical_fpp.spin_odd_highest_weights
title: Highest weights of the original odd spin modules
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.spin_highest_weights
- classical_fpp.spin_odd_action
- classical_fpp.spin_cover_smooth
source:
  spans:
  - artifact: proof-classicalfpp-spinoddhighestweights
    locator: line 89, ClassicalFPP.SpinClifford.oddRepresentation_highestWeight
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SpinOddHighestWeights
  declarations:
  - ClassicalFPP.SpinClifford.compact_rankZero_highestWeight
  - ClassicalFPP.SpinClifford.evenAction_oddHighestWeight
  - ClassicalFPP.SpinClifford.oddRepresentation_highestWeight
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Highest weights of the original odd spin modules

**Theorem.** Let $b\ge1$, let $K=\operatorname{Spin}(2b+1)$, and use the quadratic form $Q=-\sum_{j=1}^{2b+1}x_j^2$. Choose the actual lifted consecutive plane rotations $\gamma_i$, put $H_i=i\gamma_i'(0)$ in the complexified Lie algebra, and choose the positive roots $\epsilon_i\pm\epsilon_j$ for $i<j$, together with $\epsilon_i$, where $\epsilon_i(H_j)=\delta_{ij}$.

Let $V$ be a nonzero finite-dimensional complex vector space and let

$$A:\operatorname{Cl}^{0}(Q_{\mathbb C})\longrightarrow\operatorname{End}_{\mathbb C}(V)$$

be a surjective unital algebra homomorphism. The restriction of $A$ to the real compact Spin group has a highest vector of weight

$$\left(\tfrac12,\ldots,\tfrac12\right).$$

In particular, this is the highest weight of the original odd spin representation on $\bigwedge^\bullet\mathbb C^b$, with its original action. In dimension one, the Cartan-coordinate set and positive-root set are empty; every nonzero vector in a nonzero smooth representation is a highest vector.

**Proof.** The compact Spin group spans the complex even Clifford algebra. Surjectivity of $A$ therefore gives irreducibility, and the scalar $-1$ acts by $-\operatorname{id}_V$. The Clifford plane relations bound every imaginary plane eigenvalue in absolute value by $\tfrac12$. The finite-dimensional compact highest-weight theorem supplies a highest vector. Odd half-integrality and the short-root dominance inequalities force every highest-weight coordinate to equal $\tfrac12$. Applying the assertion to the original even Clifford algebra isomorphism proves the exterior-space assertion. In dimension one there are no Cartan or positive-root conditions to verify. $\square$

**Scope.** The covering, plane orientations, and Cartan-coordinate identification are the prescribed ones. The highest vector belongs to the original representation; no separate hypothesis asserting the existence of a spin highest-weight label is imposed.
