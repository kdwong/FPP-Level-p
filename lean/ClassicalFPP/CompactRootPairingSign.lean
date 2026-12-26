import ClassicalFPP.LeviChamberHalfSum
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "Φ" => Q.C.h.root
local notation "R" => Q.C.rootSystem
local notation "F" => C.form.form
local notation "p" => C.projectCompact
local notation "i" => C.includeCompact

private theorem theta_pairing (α β : Φ) :
    (R).pairing (C.thetaRootPerm α) (C.thetaRootPerm β) = (R).pairing α β := by
  change (R).root (C.thetaRootPerm α) ((R).coroot (C.thetaRootPerm β)) =
    (R).root α ((R).coroot β)
  rw [C.thetaRootPerm_weight, ← C.thetaCartan_coroot, LinearMap.comp_apply,
    C.thetaCartan_involutive]

private theorem pairing_theta_eq_swap (α : Φ) :
    (R).pairing (C.thetaRootPerm α) α = (R).pairing α (C.thetaRootPerm α) := by
  have hθ : C.thetaRootPerm (C.thetaRootPerm α) = α := by
    apply (R).root.injective
    ext H
    rw [C.thetaRootPerm_weight, LinearMap.comp_apply, C.thetaRootPerm_weight,
      LinearMap.comp_apply, C.thetaCartan_involutive]
  simpa only [hθ] using (C.theta_pairing α (C.thetaRootPerm α))

private theorem theta_pairing_gt_neg_two (α : Φ) :
    -2 < (R).pairingIn ℤ (C.thetaRootPerm α) α := by
  let β := C.thetaRootPerm α
  have h := C.pairing_theta_eq_swap α
  have hi : (R).pairingIn ℤ β α = (R).pairingIn ℤ α β := by
    apply (FaithfulSMul.algebraMap_injective ℤ ℂ)
    simpa only [(R).algebraMap_pairingIn ℤ] using h
  have hne : (R).pairingIn ℤ β α ≠ -2 := by
    intro hz
    have hneg := ((R).pairingIn_neg_two_neg_two_iff ℤ β α).mp ⟨hz, hi ▸ hz⟩
    have hv : C.root β = -C.root α := by
      ext H
      exact congrArg (fun f : Module.Dual ℂ Q.C.h ↦ f (i H)) hneg
    have ho := C.root_thetaRootPerm α
    change C.root β = C.root α at ho
    rw [ho] at hv
    let _ : IsAddTorsionFree C.Weight := .of_isTorsionFree ℂ C.Weight
    exact C.root_restrict_ne_zero α (neg_eq_self.mp hv.symm)
  have hm := (R).pairingIn_pairingIn_mem_set_of_isCrystallographic β α
  rw [← hi] at hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hm
  change -2 < (R).pairingIn ℤ β α
  omega

theorem two_mul_form_apply_root (α : Φ) (wgt : Module.Dual ℂ Q.C.h) :
    2 * (F) wgt ((R).root α) = wgt ((R).coroot α) * (F) ((R).root α) ((R).root α) := by
  have h := C.form.isOrthogonal_reflection α wgt ((R).root α)
  rw [RootPairing.reflection_apply_self, RootPairing.reflection_apply] at h
  change (F) (wgt - wgt ((R).coroot α) • (R).root α) (-(R).root α) =
    (F) wgt ((R).root α) at h
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, map_neg, smul_eq_mul] at h
  linear_combination -h

/-- The factor relating the compact root pairing to the full coroot
evaluation of a weight extended by the compact projection. -/
def restrictedRootCorootScale (α : Φ) : ℝ :=
  (((F) ((R).root α) ((R).root α) +
    (F) ((R).root (C.thetaRootPerm α)) ((R).root (C.thetaRootPerm α))).re) / 4

theorem restrictedRootCorootScale_pos (α : Φ) : 0 < C.restrictedRootCorootScale α := by
  let β := C.thetaRootPerm α
  let a := (R).root α
  let b := (R).root β
  let k := (R).pairingIn ℤ β α
  have hk : 0 < (2 : ℝ) + (k : ℝ) := by
    have hh : (-2 : ℤ) < k := C.theta_pairing_gt_neg_two α
    have hh' : (-2 : ℝ) < k := by exact_mod_cast hh
    linarith
  have hka : (R).pairing β α = (k : ℂ) := by
    exact ((R).algebraMap_pairingIn ℤ β α).symm
  have hkb : (R).pairing α β = (k : ℂ) :=
    (C.pairing_theta_eq_swap α).symm.trans hka
  have hv := D.positive (C.root α) (C.root_restrict_ne_zero α)
  rw [C.form_agrees _ _ (C.isRealWeight_root α) (C.isRealWeight_root α),
    C.root_comp_projectCompact] at hv
  have hsum : (F) (a + b) (a + b) =
      (1 + (k : ℂ) / 2) * ((F) a a + (F) b b) := by
    have ha := C.form.two_mul_apply_root_root β α
    have hb := C.form.two_mul_apply_root_root α β
    change 2 * (F) b a = (R).pairing β α * (F) a a at ha
    change 2 * (F) a b = (R).pairing α β * (F) b b at hb
    rw [hka] at ha
    rw [hkb] at hb
    simp only [map_add, LinearMap.add_apply]
    linear_combination (ha + hb) / 2
  have hpos : 0 < (((F) a a + (F) b b).re) := by
    have hc : (F) ((1 / 2 : ℂ) • (a + b)) ((1 / 2 : ℂ) • (a + b)) =
        (1 / 4 : ℂ) * (F) (a + b) (a + b) := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    change 0 < ((F) ((1 / 2 : ℂ) • (a + b)) ((1 / 2 : ℂ) • (a + b))).re at hv
    rw [hc, hsum] at hv
    have hquarter : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num [Complex.ofReal_div]
    have hcoeff : (1 + (k : ℂ) / 2) = ((1 + (k : ℝ) / 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hquarter, hcoeff] at hv
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hv
    have hpre : 0 ≤ (1 / 4 : ℝ) * (1 + (k : ℝ) / 2) :=
      mul_nonneg (by norm_num) (by linarith)
    exact pos_of_mul_pos_right (by simpa only [mul_assoc] using hv) hpre
  exact div_pos hpos (by norm_num)

/-- For a real compact weight whose extended coroot evaluation is real,
compact root pairing and full coroot evaluation have the same sign. -/
theorem weightForm_root_eq_coroot (μ : C.Weight) (hμ : C.IsRealWeight μ) (α : Φ)
    (hreal : ((μ.comp p) ((R).coroot α)).im = 0) :
    D.weightForm μ (C.root α) =
      C.restrictedRootCorootScale α * ((μ.comp p) ((R).coroot α)).re := by
  let β := C.thetaRootPerm α
  let a := (R).root α
  let b := (R).root β
  let wgt := μ.comp p
  have hfix (H : Q.C.h) : p (C.thetaCartan H) = p H := by
    change p ((2 : ℂ) • i (p H) - H) = p H
    rw [map_sub, map_smul, C.projectCompact_include, two_smul, add_sub_cancel_right]
  have hval : wgt ((R).coroot β) = wgt ((R).coroot α) := by
    change μ (p ((R).coroot β)) = μ (p ((R).coroot α))
    rw [← C.thetaCartan_coroot, hfix]
  have ha := C.two_mul_form_apply_root α wgt
  have hb := C.two_mul_form_apply_root β wgt
  change 2 * (F) wgt a = wgt ((R).coroot α) * (F) a a at ha
  change 2 * (F) wgt b = wgt ((R).coroot β) * (F) b b at hb
  rw [hval] at hb
  have he : (F) wgt ((1 / 2 : ℂ) • (a + b)) =
      (1 / 4 : ℂ) * wgt ((R).coroot α) * ((F) a a + (F) b b) := by
    simp only [map_smul, map_add, smul_eq_mul]
    linear_combination (ha + hb) / 4
  rw [C.form_agrees μ _ hμ (C.isRealWeight_root α), C.root_comp_projectCompact]
  change ((F) wgt ((1 / 2 : ℂ) • (a + b))).re =
    (((F) a a + (F) b b).re / 4) * (wgt ((R).coroot α)).re
  rw [he, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num [Complex.ofReal_div]]
  change (wgt ((R).coroot α)).im = 0 at hreal
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hreal,
    mul_zero, zero_mul, add_zero, sub_zero]
  ring

/-- A restricted root extended by the compact projection has real
evaluations on every full coroot. -/
theorem root_comp_projectCompact_coroot_real (α β : Φ) :
    (((C.root α).comp p) ((R).coroot β)).im = 0 := by
  have hre (γ : Φ) : ((R).root γ ((R).coroot β)).im = 0 := by
    change ((R).pairing γ β).im = 0
    rw [← (R).algebraMap_pairingIn ℤ]
    simp
  rw [C.root_comp_projectCompact, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num [Complex.ofReal_div]]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, hre,
    mul_zero, zero_mul, add_zero]

end ClassicalFPP.BottomLayerCartan
