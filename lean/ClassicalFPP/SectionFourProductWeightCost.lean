import ClassicalFPP.SectionFourOriginalLowestNorm

/-! Orthogonal decomposition of the original compact weight norm. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- The original invariant weight form splits orthogonally over any
partition of the original axes. -/
theorem originalNativeCompact_weightNorm_split {n p q : ℕ}
    (e : Fin n ≃ Fin p ⊕ Fin q)
    (ξ : Module.Dual ℂ (originalNativeCompactCartan n)) :
    (originalNativeCompactWeightData n).weightForm ξ ξ =
      (∑ i : Fin p, (star (originalNativeCompactWeightCoordinates n ξ (e.symm (.inl i))) *
        originalNativeCompactWeightCoordinates n ξ (e.symm (.inl i))).re) +
      (∑ j : Fin q, (star (originalNativeCompactWeightCoordinates n ξ (e.symm (.inr j))) *
        originalNativeCompactWeightCoordinates n ξ (e.symm (.inr j))).re) := by
  apply (originalNativeCompactWeightForm_apply n ξ ξ).trans
  simp only [dotProduct, Complex.re_sum, Pi.star_apply]
  exact (e.symm.sum_comp (fun i : Fin n ↦
    (star (originalNativeCompactWeightCoordinates n ξ i) *
      originalNativeCompactWeightCoordinates n ξ i).re)).symm.trans
        (Fintype.sum_sum_type _)

/-- With the first factor fixed, comparison of the full original norms
is exactly comparison of the remaining factor norms. -/
theorem originalNativeCompact_weightNorm_factor_le {n p q : ℕ}
    (e : Fin n ≃ Fin p ⊕ Fin q)
    (ξ η : Module.Dual ℂ (originalNativeCompactCartan n))
    (ζ θ : Module.Dual ℂ (originalNativeCompactCartan q))
    (hleft : ∀ i, originalNativeCompactWeightCoordinates n ξ (e.symm (.inl i)) =
      originalNativeCompactWeightCoordinates n η (e.symm (.inl i)))
    (hξ : ∀ j, originalNativeCompactWeightCoordinates n ξ (e.symm (.inr j)) =
      originalNativeCompactWeightCoordinates q ζ j)
    (hη : ∀ j, originalNativeCompactWeightCoordinates n η (e.symm (.inr j)) =
      originalNativeCompactWeightCoordinates q θ j)
    (h : (originalNativeCompactWeightData n).weightForm ξ ξ ≤
      (originalNativeCompactWeightData n).weightForm η η) :
    (originalNativeCompactWeightData q).weightForm ζ ζ ≤
      (originalNativeCompactWeightData q).weightForm θ θ := by
  have hx := originalNativeCompact_weightNorm_split e ξ
  have hy := originalNativeCompact_weightNorm_split e η
  have hb := hx.symm.le.trans (h.trans hy.le)
  simp only [hleft, hξ, hη] at hb
  have hc := (add_le_add_iff_left _).mp hb
  have hz := originalNativeCompactWeightForm_apply q ζ ζ
  have ht := originalNativeCompactWeightForm_apply q θ θ
  simp only [dotProduct, Complex.re_sum, Pi.star_apply] at hz ht
  exact hz.le.trans (hc.trans ht.ge)

end ClassicalFPP.SectionFour
