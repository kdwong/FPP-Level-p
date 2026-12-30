import AlgebraicFPP.Symplectic.DualCoordinates
import AlgebraicFPP.Symplectic.AntilinearTwist
import AlgebraicFPP.Symplectic.RadicalConjugation
import AlgebraicFPP.Symplectic.ConjugatePairAction

/-! Conjugation of normalized inflation from the unitary Levi. -/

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

open RationalComodule
namespace BlockInductionCoordinates

open Representations

theorem dual_trace (x : Q.parabolic) :
    LinearMap.trace ℂ Q.dualCoordinates.radical
      (Q.dualCoordinates.radicalAction (Q.parabolicAnti.lie x)) =
      conj (LinearMap.trace ℂ Q.radical (Q.radicalAction x)) := by
  letI : Module.Finite ℂ (Q.conjugateAmbient.image Q.radical) :=
    Q.dualCoordinates.radical_finite
  exact Q.conjugateAmbient.radical_trace _ _ Q.radicalAction x

theorem dual_determinant :
    Q.dualCoordinates.determinantCharacter = Q.realLevi.equiv Q.determinantCharacter := by
  letI : Module.Finite ℂ (Q.conjugateAmbient.image Q.radical) :=
    Q.dualCoordinates.radical_finite
  exact Q.conjugateAmbient.radical_det _ Q.radicalCoaction Q.radical_adjoint

theorem dual_inflation {Z : Representations.{0} Q.leviPair}
    {Y : Representations.{0} Q.parabolicPair} (h : Q.IsNormalizedInflation Z Y) :
    Q.dualCoordinates.IsNormalizedInflation (Q.leviAnti.obj Z) (Q.parabolicAnti.obj Y) := by
  obtain ⟨e,he,hc⟩ := h
  let L := Q.leviAnti.iso Z
  let N := Q.parabolicAnti.iso Y
  refine ⟨Antilinear.equiv L.e N.e e,?_, L.coact_twist N e Q.dual_determinant hc⟩
  exact L.action_twist N e (j := Q.projection) (j' := Q.dualCoordinates.projection)
    (r := fun x ↦ LinearMap.trace ℂ Q.radical (Q.radicalAction x))
    (r' := fun x ↦ LinearMap.trace ℂ Q.dualCoordinates.radical
      (Q.dualCoordinates.radicalAction x))
    Q.projection_real Q.dual_trace he

end BlockInductionCoordinates
end UnitaryMatrixCoordinates
end ClassicalFPP
