import ClassicalFPP.SectionFourOriginalProductHighestWeight

/-! Full defining matrices under the prescribed compact product
coordinate maps. All rational components are retained. -/

noncomputable section
open Matrix
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 300000

namespace ClassicalFPP.SectionFour

variable {n p q : ℕ} (c : Fin n → ℝ) (e : Fin n ≃ Fin p ⊕ Fin q)
local notation "c₁" => c ∘ e.symm ∘ Sum.inl
local notation "c₂" => c ∘ e.symm ∘ Sum.inr
local notation "A₀" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c
local notation "A₁" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra p (c₁)
local notation "A₂" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra q (c₂)
variable (phi : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c) ≃ₐc[ℂ]
    (ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra p (c ∘ e.symm ∘ Sum.inl) ⊗[ℝ]
      compactLeviCoordinateAlgebra q (c ∘ e.symm ∘ Sum.inr))))
  (hphi : originalCompactProductMatrixComparison n c e phi)

include phi hphi

/-- The left compact factor has exactly the original defining matrix
on the corresponding symplectic axes. -/
theorem originalCompactProductLeftCoordinate_definingMatrix :
    (compactLeviComplexDefiningMatrix p (c₁)).map
        (originalCompactProductLeftCoordinate n c e phi) =
      (compactLeviComplexDefiningMatrix n c).submatrix
        (Sum.map (fun i ↦ e.symm (.inl i)) (fun i ↦ e.symm (.inl i)))
        (Sum.map (fun i ↦ e.symm (.inl i)) (fun i ↦ e.symm (.inl i))) := by
  ext i j
  have h : phi (compactLeviComplexDefiningMatrix n c
      (Sum.map (fun i ↦ e.symm (.inl i)) (fun i ↦ e.symm (.inl i)) i)
      (Sum.map (fun i ↦ e.symm (.inl i)) (fun i ↦ e.symm (.inl i)) j)) =
      productCoordinateInl (compactLeviCoordinateAlgebra p (c₁))
        (compactLeviCoordinateAlgebra q (c₂)) (compactLeviComplexDefiningMatrix p (c₁) i j) := by
    have h := congrArg (fun M ↦ M (.inl i) (.inl j)) hphi
    cases i <;> cases j <;> exact h
  have hh := congrArg phi.symm h
  rw [phi.symm_apply_apply] at hh
  exact hh.symm

/-- The right compact factor has exactly the original defining matrix
on the complementary symplectic axes. -/
theorem originalCompactProductRightCoordinate_definingMatrix :
    (compactLeviComplexDefiningMatrix q (c₂)).map
        (originalCompactProductRightCoordinate n c e phi) =
      (compactLeviComplexDefiningMatrix n c).submatrix
        (Sum.map (fun i ↦ e.symm (.inr i)) (fun i ↦ e.symm (.inr i)))
        (Sum.map (fun i ↦ e.symm (.inr i)) (fun i ↦ e.symm (.inr i))) := by
  ext i j
  have h : phi (compactLeviComplexDefiningMatrix n c
      (Sum.map (fun i ↦ e.symm (.inr i)) (fun i ↦ e.symm (.inr i)) i)
      (Sum.map (fun i ↦ e.symm (.inr i)) (fun i ↦ e.symm (.inr i)) j)) =
      productCoordinateInr (compactLeviCoordinateAlgebra p (c₁))
        (compactLeviCoordinateAlgebra q (c₂)) (compactLeviComplexDefiningMatrix q (c₂) i j) := by
    have h := congrArg (fun M ↦ M (.inr i) (.inr j)) hphi
    cases i <;> cases j <;> exact h
  have hh := congrArg phi.symm h
  rw [phi.symm_apply_apply] at hh
  exact hh.symm

end ClassicalFPP.SectionFour
