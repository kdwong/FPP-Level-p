import SharedGK.Modules.Basic

/-! Recover a complex row from fixed real vectors and one known column. -/
noncomputable section
namespace ClassicalFPP.ShiftedAlternant
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {ι : Type} [DecidableEq ι] (f : (ι → ℂ) →ₗ[ℂ] ℂ) (k : ι)

private theorem complex_coordinates (z : ι → ℂ) :
    z = (fun i ↦ ((z i).re : ℂ)) + Complex.I • (fun i ↦ ((z i).im : ℂ)) := by
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm Complex.I,Complex.re_add_im]

theorem exchange_coordinate (i j : ι) (a u : ℂ)
    (hf : ∀ y : ι → ℝ, y i = y j → f (fun t ↦ (y t : ℂ)) = (y k : ℂ))
    (p : ι → ℂ) (hp : p i - p j = a + u)
    (ht : f p = p k + u * ((if k = j then 1 else 0) - (if k = i then 1 else 0)))
    (z : ι → ℂ) : (a+u)*f z = a*z k + u*z (Equiv.swap i j k) := by
  have he (w : ι → ℂ) (hw : w i = w j) : f w = w k := by
    conv_lhs => rw [complex_coordinates w]
    rw [map_add,map_smul,hf _ (congrArg Complex.re hw),hf _ (congrArg Complex.im hw)]
    simp only [smul_eq_mul,mul_comm Complex.I,Complex.re_add_im]
  have h : ((a+u) • z - (z i-z j) • p) i = ((a+u) • z - (z i-z j) • p) j := by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← hp]
    ring
  have hv := he _ h
  rw [map_sub,map_smul,map_smul,ht] at hv
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hv
  by_cases hi : k = i
  · subst k
    by_cases hij : i = j
    · subst j
      simp only [if_true,Equiv.swap_apply_left] at hv ⊢
      linear_combination hv
    simp only [if_neg hij,if_true,Equiv.swap_apply_left] at hv ⊢
    linear_combination hv
  by_cases hj : k = j
  · subst k
    simp only [if_neg hi,if_true,Equiv.swap_apply_right] at hv ⊢
    linear_combination hv
  simp only [if_neg hi,if_neg hj,Equiv.swap_apply_of_ne_of_ne hi hj] at hv ⊢
  linear_combination hv

theorem terminal_coordinate (i : ι) (c u : ℂ)
    (hf : ∀ y : ι → ℝ, y i = 0 → f (fun t ↦ (y t : ℂ)) = (y k : ℂ))
    (p : ι → ℂ) (hp : p i = c + u)
    (ht : f p = p k - (if k = i then 2*u else 0))
    (z : ι → ℂ) :
    (c+u)*f z = (if k = i then c-u else c+u)*z k := by
  have he (w : ι → ℂ) (hw : w i = 0) : f w = w k := by
    conv_lhs => rw [complex_coordinates w]
    rw [map_add,map_smul,hf _ (by simp [hw]),hf _ (by simp [hw])]
    simp only [smul_eq_mul,mul_comm Complex.I,Complex.re_add_im]
  have h : ((c+u) • z - z i • p) i = 0 := by
    simp [hp,mul_comm]
  have hv := he _ h
  rw [map_sub,map_smul,map_smul,ht] at hv
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hv
  by_cases hi : k = i
  · subst k
    simp only [if_true] at hv ⊢
    linear_combination hv
  simp only [if_neg hi] at hv ⊢
  linear_combination hv

end ClassicalFPP.ShiftedAlternant
