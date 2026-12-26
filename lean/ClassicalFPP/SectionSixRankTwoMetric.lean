import ClassicalFPP.SectionSixMetricProjection
import ClassicalFPP.SectionSixDegenerateChambers

/-! The reducible rank-two orthogonal metric and its chamber projection. -/

noncomputable section
open Module
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SectionSix

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem orthogonalPositiveLongRoots_rank_two (e : Basis (Fin 2) ℝ V) :
    orthogonalPositiveLongRoots e = {e 0 - e 1, e 0 + e 1} := by
  ext α
  constructor
  · intro hα
    obtain ⟨⟨i, ⟨⟨j, hij⟩, s⟩⟩, _, rfl⟩ := Finset.mem_image.mp hα
    have hi : i = 0 := Fin.ext (by have := i.isLt; have := j.isLt; change i.val < j.val at hij; omega)
    have hj : j = 1 := Fin.ext (by have := j.isLt; change i.val < j.val at hij; rw [hi] at hij; omega)
    subst i
    subst j
    cases s <;> simp [orthogonalPositiveLongRoot, orthogonalRootSign, sub_eq_add_neg]
  · intro hα
    simp only [Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl
    · apply Finset.mem_image.mpr
      exact ⟨⟨0, ⟨⟨1, by decide⟩, false⟩⟩, Finset.mem_univ _, by
        simp [orthogonalPositiveLongRoot, orthogonalRootSign, sub_eq_add_neg]⟩
    · apply Finset.mem_image.mpr
      exact ⟨⟨0, ⟨⟨1, by decide⟩, true⟩⟩, Finset.mem_univ _, by
        simp [orthogonalPositiveLongRoot, orthogonalRootSign]⟩

theorem rank_two_coordinate_chamber (e : Basis (Fin 2) ℝ V) (x : V) :
    (∀ α ∈ orthogonalPositiveLongRoots e,
      0 ≤ orthogonalWeightFunctional e (e.equivFun x) α) ↔
      0 ≤ e.equivFun x 0 + e.equivFun x 1 ∧ 0 ≤ e.equivFun x 0 - e.equivFun x 1 := by
  rw [orthogonalPositiveLongRoots_rank_two]
  constructor
  · intro h
    constructor
    · simpa only [map_add, orthogonalWeightFunctional_basis] using h (e 0 + e 1) (by simp)
    · simpa only [map_sub, orthogonalWeightFunctional_basis] using h (e 0 - e 1) (by simp)
  · rintro ⟨hu, hv⟩ α hα
    simp only [Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl
    · simpa only [map_sub, orthogonalWeightFunctional_basis] using hv
    · simpa only [map_add, orthogonalWeightFunctional_basis] using hu

theorem rank_two_bilinearForm_value (B : LinearMap.BilinForm ℝ V) (hsym : B.IsSymm)
    (e : Basis (Fin 2) ℝ V) (hd : B (e 1) (e 1) = B (e 0) (e 0)) (x y : V) :
    B x y = B (e 0) (e 0) *
        (e.equivFun x 0 * e.equivFun y 0 + e.equivFun x 1 * e.equivFun y 1) +
      B (e 0) (e 1) *
        (e.equivFun x 0 * e.equivFun y 1 + e.equivFun x 1 * e.equivFun y 0) := by
  have hx : e.equivFun x 0 • e 0 + e.equivFun x 1 • e 1 = x := by
    simpa only [Fin.sum_univ_two] using e.sum_equivFun x
  have hy : e.equivFun y 0 • e 0 + e.equivFun y 1 • e 1 = y := by
    simpa only [Fin.sum_univ_two] using e.sum_equivFun y
  have h10 : B (e 1) (e 0) = B (e 0) (e 1) := hsym.eq _ _
  calc
    _ = B (e.equivFun x 0 • e 0 + e.equivFun x 1 • e 1)
          (e.equivFun y 0 • e 0 + e.equivFun y 1 • e 1) := congrArg₂ (fun u v ↦ B u v) hx.symm hy.symm
    _ = _ := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hd, h10]
      ring

theorem rank_two_bilinearForm_sum_root (B : LinearMap.BilinForm ℝ V) (hsym : B.IsSymm)
    (e : Basis (Fin 2) ℝ V) (hd : B (e 1) (e 1) = B (e 0) (e 0)) (x : V) :
    B x (e 0 + e 1) = (B (e 0) (e 0) + B (e 0) (e 1)) *
      (e.equivFun x 0 + e.equivFun x 1) := by
  rw [rank_two_bilinearForm_value B hsym e hd]
  norm_num [Basis.equivFun_apply, Finsupp.single_apply]
  ring

theorem rank_two_bilinearForm_difference_root (B : LinearMap.BilinForm ℝ V) (hsym : B.IsSymm)
    (e : Basis (Fin 2) ℝ V) (hd : B (e 1) (e 1) = B (e 0) (e 0)) (x : V) :
    B x (e 0 - e 1) = (B (e 0) (e 0) - B (e 0) (e 1)) *
      (e.equivFun x 0 - e.equivFun x 1) := by
  rw [rank_two_bilinearForm_value B hsym e hd]
  norm_num [Basis.equivFun_apply, Finsupp.single_apply]
  ring

theorem rank_two_bilinearForm_self (B : LinearMap.BilinForm ℝ V) (hsym : B.IsSymm)
    (e : Basis (Fin 2) ℝ V) (hd : B (e 1) (e 1) = B (e 0) (e 0)) (x : V) :
    B x x = ((B (e 0) (e 0) + B (e 0) (e 1)) / 2) *
        (e.equivFun x 0 + e.equivFun x 1) ^ 2 +
      ((B (e 0) (e 0) - B (e 0) (e 1)) / 2) *
        (e.equivFun x 0 - e.equivFun x 1) ^ 2 := by
  rw [rank_two_bilinearForm_value B hsym e hd]
  ring

theorem rank_two_positive_coefficients (B : LinearMap.BilinForm ℝ V) (hsym : B.IsSymm)
    (e : Basis (Fin 2) ℝ V) (hd : B (e 1) (e 1) = B (e 0) (e 0))
    (hpos : ∀ x : V, x ≠ 0 → 0 < B x x) :
    0 < B (e 0) (e 0) + B (e 0) (e 1) ∧ 0 < B (e 0) (e 0) - B (e 0) (e 1) := by
  have hnplus : e 0 + e 1 ≠ 0 := by
    intro h
    have he := congrArg (e.coord 0) h
    norm_num [Basis.coord_apply, Finsupp.single_apply] at he
  have hnminus : e 0 - e 1 ≠ 0 := by
    intro h
    have he := congrArg (e.coord 0) h
    norm_num [Basis.coord_apply, Finsupp.single_apply] at he
  have hp := hpos (e 0 + e 1) hnplus
  have hm := hpos (e 0 - e 1) hnminus
  have h10 : B (e 1) (e 0) = B (e 0) (e 1) := hsym.eq _ _
  simp only [map_add, LinearMap.add_apply, hd, h10] at hp
  simp only [map_sub, LinearMap.sub_apply, hd, h10] at hm
  constructor <;> linarith

theorem rank_two_bilinear_chamber (B : LinearMap.BilinForm ℝ V) (hsym : B.IsSymm)
    (e : Basis (Fin 2) ℝ V) (hd : B (e 1) (e 1) = B (e 0) (e 0))
    (hu : 0 < B (e 0) (e 0) + B (e 0) (e 1))
    (hv : 0 < B (e 0) (e 0) - B (e 0) (e 1)) (x : V) :
    (∀ α ∈ orthogonalPositiveLongRoots e, 0 ≤ B x α) ↔
      0 ≤ e.equivFun x 0 + e.equivFun x 1 ∧ 0 ≤ e.equivFun x 0 - e.equivFun x 1 := by
  rw [orthogonalPositiveLongRoots_rank_two]
  constructor
  · intro h
    have hplus := h (e 0 + e 1) (by simp)
    have hminus := h (e 0 - e 1) (by simp)
    rw [rank_two_bilinearForm_sum_root B hsym e hd] at hplus
    rw [rank_two_bilinearForm_difference_root B hsym e hd] at hminus
    constructor <;> nlinarith
  · rintro ⟨hplus, hminus⟩ α hα
    simp only [Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl
    · rw [rank_two_bilinearForm_difference_root B hsym e hd]
      exact mul_nonneg hv.le hminus
    · rw [rank_two_bilinearForm_sum_root B hsym e hd]
      exact mul_nonneg hu.le hplus

theorem rank_two_projection_component_minima (e : Basis (Fin 2) ℝ V) (ν p η : V)
    (hproj : IsOrthogonalRootProjection e (orthogonalPositiveLongRoots e) ν p)
    (hηu : 0 ≤ e.equivFun η 0 + e.equivFun η 1)
    (hηv : 0 ≤ e.equivFun η 0 - e.equivFun η 1) :
    (e.equivFun p 0 + e.equivFun p 1 - (e.equivFun ν 0 + e.equivFun ν 1)) ^ 2 ≤
        (e.equivFun η 0 + e.equivFun η 1 - (e.equivFun ν 0 + e.equivFun ν 1)) ^ 2 ∧
      (e.equivFun p 0 - e.equivFun p 1 - (e.equivFun ν 0 - e.equivFun ν 1)) ^ 2 ≤
        (e.equivFun η 0 - e.equivFun η 1 - (e.equivFun ν 0 - e.equivFun ν 1)) ^ 2 := by
  obtain ⟨hpu, hpv⟩ := (rank_two_coordinate_chamber e p).mp hproj.1
  simp only [Basis.equivFun_apply] at hηu hηv hpu hpv ⊢
  let xu : Fin 2 → ℝ := fun i ↦ if i = 0 then
    ((e.equivFun η 0 + e.equivFun η 1) + (e.equivFun p 0 - e.equivFun p 1)) / 2 else
    ((e.equivFun η 0 + e.equivFun η 1) - (e.equivFun p 0 - e.equivFun p 1)) / 2
  let xv : Fin 2 → ℝ := fun i ↦ if i = 0 then
    ((e.equivFun p 0 + e.equivFun p 1) + (e.equivFun η 0 - e.equivFun η 1)) / 2 else
    ((e.equivFun p 0 + e.equivFun p 1) - (e.equivFun η 0 - e.equivFun η 1)) / 2
  have hxu : ∀ α ∈ orthogonalPositiveLongRoots e,
      0 ≤ orthogonalWeightFunctional e (e.equivFun (e.equivFun.symm xu)) α := by
    apply (rank_two_coordinate_chamber e _).mpr
    simp only [LinearEquiv.apply_symm_apply]
    norm_num [xu]
    constructor <;> linarith
  have hxv : ∀ α ∈ orthogonalPositiveLongRoots e,
      0 ≤ orthogonalWeightFunctional e (e.equivFun (e.equivFun.symm xv)) α := by
    apply (rank_two_coordinate_chamber e _).mpr
    simp only [LinearEquiv.apply_symm_apply]
    norm_num [xv]
    constructor <;> linarith
  have hminu := hproj.2 (e.equivFun.symm xu) hxu
  have hminv := hproj.2 (e.equivFun.symm xv) hxv
  simp only [orthogonalCoordinateNorm, map_sub, Pi.sub_apply, LinearEquiv.apply_symm_apply,
    Fin.sum_univ_two] at hminu hminv
  norm_num [xu, xv] at hminu hminv
  constructor <;> nlinarith only [hminu, hminv]

theorem rank_two_rootProjection_of_positive_form (B : LinearMap.BilinForm ℝ V) (hsym : B.IsSymm)
    (e : Basis (Fin 2) ℝ V) (hd : B (e 1) (e 1) = B (e 0) (e 0))
    (hpos : ∀ x : V, x ≠ 0 → 0 < B x x) (ν p : V)
    (hproj : IsOrthogonalRootProjection e (orthogonalPositiveLongRoots e) ν p) :
    IsBilinearRootProjection B (orthogonalPositiveLongRoots e) ν p := by
  obtain ⟨hu, hv⟩ := rank_two_positive_coefficients B hsym e hd hpos
  constructor
  · apply (rank_two_bilinear_chamber B hsym e hd hu hv p).mpr
    exact (rank_two_coordinate_chamber e p).mp hproj.1
  · intro η hη
    obtain ⟨hηu, hηv⟩ := (rank_two_bilinear_chamber B hsym e hd hu hv η).mp hη
    obtain ⟨hU, hV⟩ := rank_two_projection_component_minima e ν p η hproj hηu hηv
    have hU' := mul_le_mul_of_nonneg_left hU (le_of_lt (half_pos hu))
    have hV' := mul_le_mul_of_nonneg_left hV (le_of_lt (half_pos hv))
    rw [rank_two_bilinearForm_self B hsym e hd (ν - p),
      rank_two_bilinearForm_self B hsym e hd (ν - η)]
    simp only [map_sub, Pi.sub_apply]
    nlinarith only [hU', hV']

end ClassicalFPP.SectionSix
