import AlgebraicFPP.UnitaryBlockRestriction

/-! Change of the coordinate algebra of a compact block Levi. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

open ABPTV
variable {E : Type} [CommRing E] [HopfAlgebra ℂ E]

/-- Only the coordinate algebra of the compact Levi changes.
The ordered split basis and the two nilpotent radicals remain fixed. -/
def transportLeviCoordinates (a : B ≃ₐc[ℂ] E) : C.BlockInductionCoordinates d E D where
  order := Q.order
  splitBasis := Q.splitBasis
  orthonormal := Q.orthonormal
  hermitian := Q.hermitian
  support := Q.support
  parabolic := Q.parabolic
  levi := Q.levi
  radical := Q.radical
  borel := Q.borel
  parabolic_entries := Q.parabolic_entries
  levi_entries := Q.levi_entries
  radical_entries := Q.radical_entries
  borel_entries := Q.borel_entries
  levi_le := Q.levi_le
  borel_le := Q.borel_le
  projection := Q.projection
  projection_entries := Q.projection_entries
  restriction := a.toBialgHom.comp Q.restriction
  restriction_surjective := a.surjective.comp Q.restriction_surjective
  restriction_kernel := by
    rw [← Q.restriction_kernel]
    apply Ideal.ext
    intro x
    change a (Q.restriction x) = 0 ↔ Q.restriction x = 0
    exact map_eq_zero_iff a a.injective
  cartanRestriction := Q.cartanRestriction.comp a.symm.toBialgHom
  cartanRestriction_surjective := Q.cartanRestriction_surjective.comp a.symm.surjective
  cartanRestriction_kernel := by
    rw [← Q.cartanRestriction_kernel]
    apply Ideal.ext
    intro x
    change Q.cartanRestriction (a.symm (a (Q.restriction x))) = 0 ↔
      Q.cartanRestriction (Q.restriction x) = 0
    rw [BialgEquiv.symm_apply_apply]
  ambientPair := translatedPair Q.ambientPair a
  parabolicPair := translatedPair Q.parabolicPair a
  leviPair := translatedPair Q.leviPair a
  splitLeviPair := Q.splitLeviPair
  borelPair := Q.borelPair
  ambientPairPresentation := Q.ambientPairPresentation.translated a
  parabolicPairPresentation := Q.parabolicPairPresentation.translated a
  leviPairPresentation := Q.leviPairPresentation.translated a
  splitLeviPairPresentation := Q.splitLeviPairPresentation
  borelPairPresentation := Q.borelPairPresentation
  ambient_restriction := Q.ambient_restriction.translate_target a
  parabolic_inclusion := Q.parabolic_inclusion.translate a
  levi_inclusion := Q.levi_inclusion.translate a
  split_restriction := Q.split_restriction.translate_source a
  borel_inclusion := Q.borel_inclusion
  radical_finite := Q.radical_finite
  radicalCoaction := corestrictRationalComodule a.toBialgHom.toCoalgHom Q.radicalCoaction
  radical_adjoint := corestrict_linear a Q.radicalCoaction Q.ambientPair.adjoint
    Q.radical.incl.toLinearMap Q.radical_adjoint
  radicalAction := Q.radicalAction
  radical_bracket := Q.radical_bracket

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
