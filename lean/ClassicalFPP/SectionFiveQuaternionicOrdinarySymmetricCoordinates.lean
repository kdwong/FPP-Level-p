import ClassicalFPP.SectionFiveQuaternionicOrdinarySymmetricCoefficient
import ClassicalFPP.SymmetricPowerHomogeneous
import ClassicalFPP.SymmetricPowerLinearEquiv
import ClassicalFPP.SymmetricHomogeneousCoordinates
import ClassicalFPP.SectionFiveQuaternionicLineHighest

/-! Prescribed symmetric-tensor coordinates on the actual ordinary line coefficients. -/

noncomputable section
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ) (i : Fin s) (k : ℕ)
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d
local notation "U" => quaternionicResidualOrdinaryFibreDefiningModule s m d (d i)
local notation "Z" => quaternionicResidualOrdinarySymmetricLine s m i k
local notation "E" => quaternionicResidualRegularFibreCoordinates s m i
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (M).Presentation := quaternionicResidualOrdinaryLeviPresentation s m d
private local instance : FiniteDimensional ℂ (U).V :=
  quaternionicResidualOrdinaryFibreDefiningModule_finite s m d (d i)
local notation "F" => Representations.symmetricPowerHomogeneousEquiv U k

/-- The actual homogeneous line coefficient is identified with the
literal symmetric power of the prescribed two defining coordinates. -/
def quaternionicResidualOrdinarySymmetricLineCoordinates :
    (Z).V ≃ₗ[ℂ] Sym[ℂ]^k (ℂ × ℂ) := by
  let X : Representations M := U
  let e : X.V ≃ₗ[ℂ] (ℂ × ℂ) := E
  unfold quaternionicResidualOrdinarySymmetricLine
  exact Representations.symmetricHomogeneousCoordinatesEquiv (P := M) X e k

local notation "C" => quaternionicResidualOrdinarySymmetricLineCoordinates s m i k

theorem quaternionicResidualOrdinarySymmetricLineCoordinates_tprod (v : Fin k → (U).V) :
    (C) (Representations.symmetricPowerHomogeneousMap U k (SymmetricPower.tprod ℂ v)) =
      SymmetricPower.tprod ℂ ((E) ∘ v) :=
  Representations.symmetricHomogeneousCoordinatesEquiv_tprod (P := M) U E k v

theorem quaternionicResidualOrdinarySymmetricLineCoordinates_symm_tprod
    (v : Fin k → ℂ × ℂ) :
    (((C).symm (SymmetricPower.tprod ℂ v)).val) =
      ∏ j, SymmetricAlgebra.ι ℂ (U).V ((E).symm (v j)) :=
  Representations.symmetricHomogeneousCoordinatesEquiv_symm_tprod (P := M) U E k v

/-- The distinguished line vector is the inverse image of the original
highest symmetric tensor under the prescribed defining coordinates. -/
def quaternionicResidualOrdinarySymmetricLineHighest : (Z).V :=
  (C).symm (quaternionicLineComplexHighest k)

theorem quaternionicResidualOrdinarySymmetricLineHighest_ne_zero :
    quaternionicResidualOrdinarySymmetricLineHighest s m i k ≠ 0 := by
  unfold quaternionicResidualOrdinarySymmetricLineHighest
  intro h
  apply quaternionicLineComplexHighest_ne_zero k
  apply (C).symm.injective
  exact h.trans (map_zero (C).symm).symm

end ClassicalFPP.SectionFive
