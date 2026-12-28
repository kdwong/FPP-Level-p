---
id: classical_fpp.spin_odd_action
title: Clifford multiplication on the prescribed odd spin module
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.spin_representations
- classical_fpp.spin_clifford_maps
source:
  spans:
  - artifact: proof-classicalfpp-spinoddaction
    locator: line 81, ClassicalFPP.SpinClifford.odd_multiplication_covariant
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SpinOddAction
  declarations:
  - ClassicalFPP.SpinClifford.oddCliffordAction
  - ClassicalFPP.SpinClifford.oddCliffordAction_even
  - ClassicalFPP.SpinClifford.oddCliffordAction_representation
  - ClassicalFPP.SpinClifford.odd_multiplication_covariant
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Clifford multiplication on the prescribed odd spin module

**Statement.** Let $r\in\mathbb N$, let $E=\mathbb R^{2r+1}$ with its standard Euclidean form, let $\Delta=\bigwedge\mathbb C^r$, and let $\mu$ be its prescribed odd spin representation. There is a complex Clifford action on the same space $\Delta$ whose restriction to the even Clifford algebra equals the prescribed even action. The induced action of the actual real group $\operatorname{Spin}(E)$ equals $\mu$. For every $v,w\in E$ and $g\in\operatorname{Spin}(E)$, its Clifford multiplication satisfies

$$c(v)c(w)+c(w)c(v)=-2\langle v,w\rangle,\qquad
c(gv)\mu(g)=\mu(g)c(v).$$

**Proof plan.**

1. Use the existing augmented exterior Clifford action. Its restriction to the even algebra is the existing even Clifford equivalence. Transport both through the same coordinate isometry and equality of quadratic forms. Apply the proved general Clifford anticommutator and covariance identities. $\square$

**Scope.** The exterior space and the actual odd spin action are unchanged. The chosen augmented-coordinate identification fixes the extension. Highest-weight coordinates, residual branching, and the principal-series differential comparison remain separate.
