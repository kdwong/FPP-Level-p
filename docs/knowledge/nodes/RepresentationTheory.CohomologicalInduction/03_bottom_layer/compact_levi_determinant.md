---
id: classical_fpp.compact_levi_determinant
title: Triviality of the compact Levi determinant
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.compact_relative_degree
- classical_fpp.compact_levi_grading
- classical_fpp.determinant_hermitian_adjoint
- classical_fpp.rational_point_separation
source:
  spans:
  - artifact: proof-classicalfpp-compactlevideterminantuntwist
    locator: line 95, ClassicalFPP.ProperThetaStableParabolic.compactLeviDeterminantUntwist
lean:
  repository: fpp
  modules:
  - ClassicalFPP.PairedQuotientDeterminant
  - ClassicalFPP.CartanCompactKillingForm
  - ClassicalFPP.TopExteriorDeterminant
  - ClassicalFPP.RationalTopExteriorDeterminant
  - ClassicalFPP.CompactLeviDeterminant
  - ClassicalFPP.CompactLeviDeterminantUntwist
  declarations:
  - ClassicalFPP.det_mul_det_eq_one_of_perfectPairing
  - ClassicalFPP.det_quotient_eq_one_of_perfectPairing
  - ClassicalFPP.CartanPair.compactKillingForm_separating
  - ClassicalFPP.topExteriorMap_eq_det
  - ClassicalFPP.RationalComodule.topExteriorDualCoact_eq_tmul_one
  - ClassicalFPP.ProperThetaStableParabolic.compactLevi_quotient_det_atPoint
  - ClassicalFPP.ProperThetaStableParabolic.compactLevi_quotient_topDual_coact
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviDeterminantUntwist
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Triviality of the compact Levi determinant

**Statement.** Let $M$ be the algebraic compact Levi subgroup of a parabolic determined by an imaginary compact grading element. Let $W=\mathfrak k/(\mathfrak l\cap\mathfrak k)$ and $d=\dim_{\mathbb C} W$. Every complex point of $M$ acts on $W$ with determinant one. If these points separate the coordinate algebra of $M$, the coaction on the dual top exterior power is $\omega\mapsto\omega\otimes 1$. A linear identification of the dual determinant line with $\mathbb C$ gives an isomorphism from the determinant-twisted coefficient module to the original module.

**Proof.** The positive and negative compact grading spaces are complementary in $W$. The Killing form restricts nondegenerately to $\mathfrak k$, since the compact and noncompact eigenspaces of the Cartan involution are orthogonal. Its restriction pairs the two nonzero grading parts perfectly. Indeed, the negative grading space is orthogonal to the zero and negative parts, and the positive and negative compact grading spaces have equal dimension. Each point of $M$ preserves the grading and the Killing form, so its actions on the two summands are contragredient. The determinants multiply to one. On the dual top exterior power the point action is therefore the identity, and separation of the coordinate algebra determines the asserted coaction. With zero Lie algebra action on the line, any linear identification $\varepsilon$ of the line with $\mathbb C$ gives the equivariant isomorphism $\omega\otimes v\mapsto\varepsilon(\omega)v$. $\square$
