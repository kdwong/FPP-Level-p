---
id: classical_fpp.spin_residual_axis_action
title: The even residual Clifford action on the original axis eigenspaces
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.spin_residual_coordinates
- classical_fpp.spin_residual_volume_labels
- classical_fpp.spin_odd_branching
source:
  spans:
  - artifact: proof-classicalfpp-spinresidualaxissurjectivity
    locator: line 32, ClassicalFPP.SpinClifford.residualAxisEvenAction_surjective
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SpinResidualAxisAction
  - ClassicalFPP.SpinResidualActionTransport
  - ClassicalFPP.SpinResidualAxisSurjectivity
  declarations:
  - ClassicalFPP.SpinClifford.residualAxisEvenAction
  - ClassicalFPP.SpinClifford.residualAxisEvenAction_apply_val
  - ClassicalFPP.SpinClifford.residualAxisEvenAction_volume
  - ClassicalFPP.SpinClifford.fullRepresentation_residualCoordinateAction
  - ClassicalFPP.SpinClifford.residualAxisEvenAction_representation
  - ClassicalFPP.SpinClifford.residualAxisEvenAction_surjective
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The even residual Clifford action on the original axis eigenspaces

**Theorem.** Let $I$ be a finite ordered set of cardinality $2r+1$, let $X\ne0$ be a complex vector space, and let

$$F:\operatorname{Cl}(\mathbb C^I,-\textstyle\sum_i x_i^2)
\longrightarrow\operatorname{End}_{\mathbb C}(X)$$

be a unital algebra homomorphism whose restriction to the even Clifford algebra is surjective. Fix $i_0\in I$, give $J=I\setminus\{i_0\}$ the induced order, and put

$$P=-iF(c_I(e_{i_0})),\qquad W_\varepsilon=\ker(P-\varepsilon),\quad\varepsilon\in\{1,-1\}.$$

All coordinate spaces carry the negative sum-of-squares form, and $c_I$ denotes the canonical Clifford generator. Let $\Omega_I$ and $\Omega_J$ be the ordered normalized volumes, with phase $i^{d(d+1)/2}$ in dimension $d$. Write $\eta\in\{1,-1\}$ for the scalar by which $F(\Omega_I)$ acts. Let $e_I$ and $e_J$ denote the increasing exterior products of their standard bases, define $q\in\{1,-1\}$ by $e_{i_0}\wedge e_J=q e_I$, and put $\kappa=(-1)^{r+1}q\eta$.

Extension by zero $\mathbb C^J\to\mathbb C^I$ induces a surjective algebra homomorphism

$$A_\varepsilon:\operatorname{Cl}^0(\mathbb C^J)
\longrightarrow\operatorname{End}_{\mathbb C}(W_\varepsilon),\qquad
A_\varepsilon(a)v=F(\operatorname{Cl}(\iota)(a))v.$$

The underlying vectors, axis eigenspaces, and ambient Clifford operators are unchanged. Moreover,

$$A_\varepsilon(\Omega_J)=\kappa\varepsilon\,\operatorname{id}_{W_\varepsilon}.$$

The restriction of $A_\varepsilon$ to the real Spin group is exactly the original residual Spin action, under the quadratic isometry $\mathbb R^J\simeq\{x:x_{i_0}=0\}$ and the canonical complexification homomorphism of Clifford algebras.

**Proof.** The ordered-volume comparison gives $F(\operatorname{Cl}(\iota)(\Omega_J))=\kappa P$. Normalized volume commutes with the even Clifford algebra. Since $\kappa^2=1$, every complementary even Clifford operator commutes with $P$ and therefore preserves $W_\varepsilon$. Restriction defines $A_\varepsilon$ and gives its asserted volume scalar.

Complexification commutes with the complementary-coordinate embedding: both algebra homomorphisms agree on every generating basis vector. Thus the induced real Spin action is the original residual action. Its operators span $\operatorname{End}_{\mathbb C}(W_\varepsilon)$ by the residual Spin spanning theorem. These operators belong to the linear range of $A_\varepsilon$, which therefore equals the entire endomorphism algebra. $\square$
