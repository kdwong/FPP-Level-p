import AlgebraicFPP.Symplectic.UnitaryInducingOrientations

/-! Induction coordinates depend only on the pair and its matrix realization. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}

/-- The same matrix coordinates on a family of representations
with the same real structure. -/
def onContext (C : UnitaryMatrixCoordinates F) (G : UnitarySignatureContext P p q)
    (h : G.conjugation = F.conjugation) : UnitaryMatrixCoordinates G where
  compact := C.compact
  lie := C.lie
  inclusion := C.inclusion
  adjoint := C.adjoint
  compactConjugation := by rw [h]; exact C.compactConjugation
  lieConjugation := by rw [h]; exact C.lieConjugation

variable (G : UnitarySignatureContext P p q) (h : G.conjugation = F.conjugation)

/-- All five pairs, the two compact restrictions and their
presentations are independent of the choice of a constituent. -/
def BlockInductionCoordinates.onContext
    {B D : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
    (Q : C.BlockInductionCoordinates d B D) :
    (C.onContext G h).BlockInductionCoordinates d B D where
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
  restriction := Q.restriction
  restriction_surjective := Q.restriction_surjective
  restriction_kernel := Q.restriction_kernel
  cartanRestriction := Q.cartanRestriction
  cartanRestriction_surjective := Q.cartanRestriction_surjective
  cartanRestriction_kernel := Q.cartanRestriction_kernel
  ambientPair := Q.ambientPair
  parabolicPair := Q.parabolicPair
  leviPair := Q.leviPair
  splitLeviPair := Q.splitLeviPair
  borelPair := Q.borelPair
  ambientPairPresentation := Q.ambientPairPresentation
  parabolicPairPresentation := Q.parabolicPairPresentation
  leviPairPresentation := Q.leviPairPresentation
  splitLeviPairPresentation := Q.splitLeviPairPresentation
  borelPairPresentation := Q.borelPairPresentation
  ambient_restriction := Q.ambient_restriction
  parabolic_inclusion := Q.parabolic_inclusion
  levi_inclusion := Q.levi_inclusion
  split_restriction := Q.split_restriction
  borel_inclusion := Q.borel_inclusion
  radical_finite := Q.radical_finite
  radicalCoaction := Q.radicalCoaction
  radical_adjoint := Q.radical_adjoint
  radicalAction := Q.radicalAction
  radical_bracket := Q.radical_bracket

theorem InInducedSeries.onContext {X : Representations.{0} P}
    (hX : C.InInducedSeries d X) : (C.onContext G h).InInducedSeries d X := by
  obtain ⟨B,D,hB,hD,hBH,hDH,Q,hQ⟩ := hX
  letI := hB
  letI := hD
  letI := hBH
  letI := hDH
  exact ⟨B,D,hB,hD,hBH,hDH,Q.onContext G h,hQ⟩

end UnitaryMatrixCoordinates

end ClassicalFPP
