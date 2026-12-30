import AlgebraicFPP.Symplectic.DualSubgroups
import AlgebraicFPP.Symplectic.ReversedProjection
import AlgebraicFPP.Symplectic.UnitaryFlagKernels
import AlgebraicFPP.Symplectic.PairAntiRadical

/-! The reversed matrix and pair data for the two induction functors. -/

noncomputable section
open Matrix WithConv ClassicalFPP.SectionFour
open scoped TensorProduct Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
    {F : UnitarySignatureContext P p q}

    {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
    {B D : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
    (Q : C.BlockInductionCoordinates d B D)

namespace UnitaryMatrixCoordinates
local notation "M" => UnitaryMatrixLie p q
local notation "J" => unitarySignatureMatrix p q
local notation "Kpts" => WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)

open UnitaryCompactCoordinates
local notation "W" => (flagElement p q : UnitaryMatrixLie p q)
local notation "π" => reverseRows p q


open ABPTV RationalComodule
namespace BlockInductionCoordinates

/-- The induction datum attached to the contragredient block parameter.
The two compact coordinate rings are unchanged. -/
def dualCoordinates : C.BlockInductionCoordinates d.dual B D where
  order := Q.order.trans d.dualSlots.symm
  splitBasis := Q.dualBasis
  orthonormal := Q.dualBasis_orthonormal
  hermitian := Q.dualBasis_hermitian
  support := Q.dualBasis_support
  parabolic := Q.conjugateAmbient.image Q.parabolic
  levi := Q.conjugateAmbient.image Q.levi
  radical := Q.conjugateAmbient.image Q.radical
  borel := Q.conjugateAmbient.image Q.borel
  parabolic_entries := Q.reversed_parabolic
  levi_entries := Q.reversed_levi
  radical_entries := Q.reversed_radical
  borel_entries := Q.reversed_borel
  levi_le := Q.conjugateAmbient.image_mono _ _ Q.levi_le
  borel_le := Q.conjugateAmbient.image_mono _ _ Q.borel_le
  projection := Q.conjugateAmbient.hom _ _ Q.projection
  projection_entries := Q.reversed_projection
  restriction := Q.dualRestriction
  restriction_surjective := Q.dualRestriction_onto
  restriction_kernel := Q.dualRestriction_kernel
  cartanRestriction := Q.cartanRestriction
  cartanRestriction_surjective := Q.cartanRestriction_surjective
  cartanRestriction_kernel := Q.dualCartan_kernel
  ambientPair := Q.newAmbient
  parabolicPair := Q.newParabolic_stable.pair
  leviPair := Q.newLevi_stable.pair
  splitLeviPair := Q.newSplitLevi
  borelPair := Q.newBorel_stable.pair
  ambient_restriction := Q.newAmbient_restriction
  parabolic_inclusion := Q.newParabolic_stable.inclusion
  levi_inclusion := Q.newLevi_stable.inclusion
  split_restriction := Q.newSplitLevi_restriction
  borel_inclusion := Q.newBorel_inclusion
  radical_finite := Module.Finite.of_surjective (Q.conjugateAmbient.sub Q.radical).toLinearMap
    (Q.conjugateAmbient.sub Q.radical).surjective
  radicalCoaction := Q.conjugateAmbient.radicalCoaction _ Q.radicalCoaction Q.radical_adjoint
  radical_adjoint := Q.conjugateAmbient.radical_adjoint _ Q.radicalCoaction Q.radical_adjoint
  radicalAction := Q.conjugateAmbient.radicalAction _ _ Q.radicalAction
  radical_bracket := Q.conjugateAmbient.radicalAction_bracket _ _ Q.radicalAction Q.radical_bracket

end BlockInductionCoordinates
end UnitaryMatrixCoordinates
end ClassicalFPP
