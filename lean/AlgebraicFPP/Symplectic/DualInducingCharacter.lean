import AlgebraicFPP.Symplectic.DualCoordinates
import AlgebraicFPP.Symplectic.OppositeCharacter
import AlgebraicFPP.Symplectic.OppositeDifferential
import AlgebraicFPP.Symplectic.ConjugateScalar

/-! The conjugate of the actual one-dimensional inducing module. -/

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

theorem dual_differential (x : Q.borel) :
    unitaryInducingDifferential (d := d.dual) Q.dualCoordinates.order
      (Q.dualCoordinates.splitLie (Q.borelAnti.lie x : g)) =
      conj (unitaryInducingDifferential (d := d) Q.order (Q.splitLie x)) := by
  change unitaryInducingDifferential (d := d.dual) (Q.order.trans d.dualSlots.symm)
    ((Q.dualBasis⁻¹ : M) * C.lie (Q.conjugateAmbient.lie x) * (Q.dualBasis : M)) = _
  rw [Q.reversed_split]
  exact Q.reflected_differential x

theorem dual_coordinate (k : D →ₐ[ℂ] ℂ) (i : Fin (p+q)) :
    unitaryInducingCartanCoordinate Q.dualCoordinates k i =
      unitaryInducingCartanCoordinate Q k i := by
  change k (Q.cartanRestriction (Q.restriction
    (C.flagCoordinates (C.splitCompactMatrix Q.dualBasis i i)))) = _
  rw [Q.flagCoordinates_split]
  rfl

/-- Both the differential and the entire compact inducing character
have the required transformation law. -/
theorem dual_inducing {Z : Representations.{0} Q.borelPair} (h : Q.HasInducingCharacter Z) :
    Q.dualCoordinates.HasInducingCharacter (Q.borelAnti.obj Z) := by
  obtain ⟨hd,hz,a,ha,hk⟩ := h
  refine ⟨Q.borelAnti.dimension_one Z hd,?_,fun i ↦ -a i,Q.negative_exponents ha,?_⟩
  · intro x v
    obtain ⟨x,rfl⟩ := Q.borelAnti.lie.surjective x
    change (Q.borelAnti.obj Z).action (Q.borelAnti.lie x) v =
      unitaryInducingDifferential (d := d.dual) Q.dualCoordinates.order
        (Q.dualCoordinates.splitLie (Q.borelAnti.lie x : g)) • v
    rw [Q.dual_differential]
    exact Q.borelAnti.lie_scalar Z x _ (hz x) v
  intro k v
  change atPoint (toConv k).ofConv (Q.borelAnti.obj Z).coaction v =
    (∏ i, unitaryInducingCartanCoordinate Q.dualCoordinates k i ^ (-a i)) • v
  simp only [Q.dual_coordinate]
  rw [← Q.real_character (toConv k)]
  exact Q.borelAnti.point_scalar Z (toConv k) _ (hk _) v

end BlockInductionCoordinates
end UnitaryMatrixCoordinates
end ClassicalFPP
