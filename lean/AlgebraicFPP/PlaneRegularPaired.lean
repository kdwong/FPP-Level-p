import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneToralRegular
import AlgebraicFPP.PlaneLaurentSurjection

/-! Regularity of the diagonal rotations on the generated group. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 520000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading.PlaneRotation
open SectionSeven.Axes ABPTV.InvariantDifferentials CompactFactor RationalComodule Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {A : Type} [CommRing A] [HopfAlgebra ℂ A]
local notation "T" => DiagonalLaurentCoordinate (Fin n)
local notation "ι" => Fin n × Bool
local notation "𝔞" => AlgebraicGroupLieAlgebra ℂ A

variable (r : A →ₐc[ℂ] DiagonalLaurentCoordinate (Fin n))
  (P : AlgebraicGroupLieAlgebra ℂ A →ₗ⁅ℂ⁆ Matrix (Fin n × Bool) (Fin n × Bool) ℂ)
  (hr : ∀ i, P (coordinateTangentMap r (diagonalLaurentTangent i)) =
    Complex.I • skewUnit (i,true) (i,false))

include hr in
theorem toral_range (x : Fin n → ℂ) : ∃ D : AlgebraicGroupLieAlgebra ℂ (T),
    P (coordinateTangentMap r D) = toral x := by
  refine ⟨∑ i, (x i / Complex.I) • diagonalLaurentTangent i, ?_⟩
  rw [map_sum,map_sum,toral]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,hr,smul_smul,div_mul_cancel₀ _ Complex.I_ne_zero]

include hr in
theorem regular_paired (hi : Function.Injective P)
    (hs : ∀ Y : Matrix (ι) (ι) ℂ, (∃ X : 𝔞, P X = Y) ↔ Yᵀ = -Y) : Regular r := by
  obtain ⟨x,hx⟩ := exists_regular n
  obtain ⟨D,hD⟩ := toral_range r P hr x
  refine ⟨D,fun X ↦ ?_⟩
  obtain ⟨a,Z,hz,e⟩ := toral_regular x hx (P X) ((hs _).mp ⟨X,rfl⟩)
  obtain ⟨W,hw⟩ := (hs _).mpr hz
  obtain ⟨b,hb⟩ := toral_range r P hr a
  refine ⟨b,W,hi ?_⟩
  rw [map_add, P.map_lie,hw,hD,hb]
  exact e

#print axioms regular_paired
end ClassicalFPP.OrdinaryGrading.PlaneRotation
