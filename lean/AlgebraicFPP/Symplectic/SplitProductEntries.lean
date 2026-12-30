import AlgebraicFPP.Symplectic.ProductGradingSpaces
import AlgebraicFPP.Symplectic.MatrixGradingEntries
import ClassicalFPP.SectionFourOriginalGradedCompact

/-! The grading spaces of a signed symplectic Levi when a further
grading acts through a single matrix factor. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

open SectionSix

variable {n m : ℕ} (c t : Fin n → ℝ)
local notation "L" => originalGradedLevi n c
local notation "H" => originalNativeFullCartanParameter n t
local notation "h" => LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c) (H)
local notation "D" => LieAlgebra.ad ℂ (L) (h)
local notation "T" => originalCompactGradingAction n t

theorem split_grading_in_levi (U : Set ℂ) (x : L) :
    x.val ∈ originalGradingPart n t U ↔ x ∈ ⨆ z ∈ U, (D).eigenspace z := by
  constructor
  · intro hx
    have he := map_gradingSum_mem (T) (D) (originalGradedLeviLinear n c)
      (originalGradedLeviLinear_cartan n c (H)) U hx
    rwa [originalGradedLeviLinear_left] at he
  · exact map_gradingSum_mem (D) (T) (L).incl.toLinearMap (fun _ ↦ rfl) U

variable {S : Type} [LieRing S] [LieAlgebra ℂ S]

theorem split_product_entries
    (E : (Matrix (Fin m) (Fin m) ℂ × S) ≃ₗ⁅ℂ⁆ (L)) (u : Fin m → ℝ)
    (hd : (E.symm (h)).1 = diagonal fun i ↦ (u i : ℂ))
    (hy : ∀ y : S, ⁅(E.symm (h)).2,y⁆ = 0)
    (U : Set ℂ) (x : Matrix (Fin m) (Fin m) ℂ) (y : S) :
    (E (x,y)).val ∈ originalGradingPart n t U ↔
      (∀ i j, (u i : ℂ) - (u j : ℂ) ∉ U → x i j = 0) ∧ (0 ∉ U → y = 0) := by
  have he (z : Matrix (Fin m) (Fin m) ℂ × S) :
      E.symm ((D) (E z)) = (matrixGradingAction u z.1,0) := by
    change E.symm ⁅(h),E z⁆ = _
    rw [E.symm.map_lie,E.symm_apply_apply]
    refine Prod.ext ?_ (hy _)
    change ⁅(E.symm (h)).1,z.1⁆ = _
    rw [hd]
    rfl
  rw [split_grading_in_levi]
  exact (mem_gradingSum_prod_zero_iff E.toLinearEquiv (matrixGradingAction u) (D) he U
    (x,y)).trans (and_congr (matrix_grading_entries u U x) Iff.rfl)

end ClassicalFPP.SectionFour
