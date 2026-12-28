---
id: classical_fpp.spin_representations
title: Compact spin and half-spin representations
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses: []
source:
  spans:
  - artifact: proof-classicalfpp-spinrepresentations
    locator: line 125, ClassicalFPP.SpinClifford.halfRepresentation_irreducible
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SpinRepresentations
  declarations:
  - ClassicalFPP.SpinClifford.compactSpin_span
  - ClassicalFPP.SpinClifford.representation_irreducible
  - ClassicalFPP.SpinClifford.representation_centralSign
  - ClassicalFPP.SpinClifford.evenCliffordEquiv
  - ClassicalFPP.SpinClifford.oddCliffordEquiv
  - ClassicalFPP.SpinClifford.oddRepresentation_irreducible
  - ClassicalFPP.SpinClifford.halfRepresentation_irreducible
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Compact spin and half-spin representations

**Statement.** Let $E=\mathbb R^n$ with Clifford relation $v^2=-\|v\|^2$. The image of $\operatorname{Spin}(E)$ spans the complex even Clifford algebra. In odd dimension its exterior realization is irreducible. In positive even dimension the two normalized-volume eigenspaces are nonzero irreducible representations. The central element $-1$ acts as minus the identity.

**Proof plan.**

1. Every ordered even coordinate monomial is a real spin-group element. Apply the existing Clifford basis theorem and the existing exterior algebra realizations.
2. Surjectivity of the even Clifford action implies irreducibility. For half-spin spaces use the existing surjectivity and nontriviality theorems for the normalized-volume eigenspaces. $\square$

**Scope.** These are representations of the actual real compact spin group. Identification of their highest-weight coordinates and their restriction multiplicities remains separate.
