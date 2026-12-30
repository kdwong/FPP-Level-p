import SharedGK.Modules.Basic
import AlgebraicFPP.RealFinalReflection

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n m : ℕ} {odd : Bool}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
namespace Matrices

open CategoryTheory Langlands.HarishChandra ABPTV
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {N : ℕ}


variable (M : Matrices D (m+1) false)

theorem reflected_negative (h : M.q D.positiveElement (Fin.last m) = 0)
    (κ : Fin (m+1) → ℕ) :
    rowWeight (D := D) (M.reflect h).e (negative κ) = weight M.q (row κ) := by
  apply M.axes.ext
  intro i
  have he (j : Fin (m+1)) :
      (M.reflect h).e j (M.axes i) =
        if i = j then (if j = Fin.last m then -1 else 1) else 0 := by
    change (M.reflect h).q (M.axes i) j = _
    rw [M.reflected_axis]
    split_ifs <;> simp_all
  rw [M.weight_axes]
  simp only [rowWeight,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,he,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  by_cases hi : i = Fin.last m <;> simp [negative,hi,TypeC.row]

theorem negative_of_zero (κ : Fin (m+1) → ℕ) (h : κ (Fin.last m) = 0) :
    rowWeight (D := D) M.e (negative κ) = weight M.q (row κ) := by
  apply M.axes.ext
  intro i
  have he (j : Fin (m+1)) : M.e j (M.axes i) = if i = j then 1 else 0 := M.axes_apply i j
  rw [M.weight_axes]
  simp only [rowWeight,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,he,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  by_cases hi : i = Fin.last m <;> simp [negative,hi,h,TypeC.row]

/-- The two signed rows describe the same set of constituents in
either orientation of the last plane, including when they coincide. -/
theorem reflected_constituent (h : M.q D.positiveElement (Fin.last m) = 0)
    (κ : Fin (m+1) → ℕ) (δ : CompactType A₀) :
    M.Constituent κ δ ↔ (M.reflect h).Constituent κ δ := by
  unfold Constituent
  rw [← M.reflected_row h,M.reflected_negative h]
  rcases Nat.eq_zero_or_pos (κ (Fin.last m)) with hz|hp
  · rw [M.negative_of_zero κ hz]
  · simp only [hp,true_and,or_comm]

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
