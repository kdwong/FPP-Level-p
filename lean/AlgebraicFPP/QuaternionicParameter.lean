import AlgebraicFPP.QuaternionicPairing
import AlgebraicFPP.QuaternionicAngularOrder

/-! The compact parameter attached to a partition of the quaternionic group. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeC
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
open ClassicalFPP.SectionSeven ClassicalFPP.SectionEight Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "J" => Fin n ⊕ Fin n

namespace Matrices
variable (C : Matrices D n)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta
variable (μ : Fin n → ℕ)

theorem compact_shift :
    weight C.q (row μ) + 2 • D.rho = weight C.q (shiftedCompactRow μ) := by
  have he : shiftedCompactRow μ = row μ + (row (fun i ↦ n - i.val) +
      row (fun i ↦ n - i.val)) := by
    funext i
    simp [shiftedCompactRow,row,two_mul]
  rw [he,map_add,map_add,C.rho_row,two_smul ℕ]

/-- The shift by twice the compact half-sum and the subtraction of the
full half-sum add one to every coordinate, including zero coordinates. -/
theorem parameter_shift :
    weight C.q (row μ) + 2 • D.rho -
      (1 / 2 : ℂ) • (∑ a ∈ Finset.univ.filter (fun a : C.fullCartan.h.root ↦
        True ∧ C.fullCartan.rootBase.IsPos a),
          (C.fullCartan.rootSystem.root a).comp C.diagonalInclusion) =
      weight C.q (shiftedRow μ) := by
  have he : shiftedRow μ = row μ + fun _ ↦ 1 := rfl
  rw [C.restricted_rho,C.sum_x,he,map_add,two_smul ℕ]
  abel

/-- The grading can merge adjacent parameter blocks. It cannot reverse
their order. Consequently its parabolic contains the parameter parabolic. -/
theorem parameter_contains (a : C.fullCartan.h.root)
    (h : 0 ≤ D.weightForm (weight C.q (shiftedRow μ))
      ((C.fullCartan.rootSystem.root a).comp C.diagonalInclusion)) :
    0 ≤ (a.val (C.grading μ)).re := by
  obtain ⟨i,j,_,hr⟩ := C.fullCoordinates.roots a
  have hs := grading_of_shifted_order μ i j ((C.pairing_iff _ a i j hr).mp h)
  change 0 ≤ (C.fullCartan.rootSystem.root a (C.grading μ)).re
  rw [hr,LinearMap.sub_apply,Complex.sub_re,sub_nonneg]
  let F := C.matrixRealization.coordinates (C.grading μ)
  change (F.e j (C.grading μ)).re ≤ (F.e i (C.grading μ)).re
  rw [C.grading_entry,C.grading_entry,Complex.ofReal_re,Complex.ofReal_re]
  exact hs

end Matrices
end TypeC
end ClassicalFPP.SectionNine
