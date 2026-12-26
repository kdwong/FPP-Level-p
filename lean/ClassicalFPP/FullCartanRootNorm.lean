import ClassicalFPP.RestrictedSignedRootNorm
import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear

set_option quotPrecheck false
set_option maxHeartbeats 1400000

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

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
local notation "W" => Module.Dual ℂ Q.C.h
local notation "σ" => C.thetaRootPairingAut
local notation "i" => C.includeCompact
local notation "proj" => C.projectCompact
local notation "F" => C.thetaAveragedCartanForm
local notation "B₀" => (R).RootForm

private theorem canonical_rootLength_real (α : Φ) :
    ((B₀) ((R).root α) ((R).root α)).im = 0 := by
  have hpair (β : Φ) : ((R).pairing α β).im = 0 := by
    rw [← (R).algebraMap_pairingIn ℤ]
    simp
  rw [(R).rootForm_root_self, Complex.im_sum]
  simp only [Complex.mul_im, hpair, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]

private theorem canonical_rootLength_pos (α : Φ) :
    0 < ((B₀) ((R).root α) ((R).root α)).re := by
  have hpair (β : Φ) : ((R).pairing α β).im = 0 := by
    rw [← (R).algebraMap_pairingIn ℤ]
    simp
  rw [(R).rootForm_root_self, Complex.re_sum]
  simp only [Complex.mul_re, hpair, mul_zero, sub_zero]
  refine Finset.sum_pos' (fun β _ ↦ mul_self_nonneg _) ⟨α, Finset.mem_univ _, ?_⟩
  norm_num [(R).pairing_same]

/-- The averaged full Cartan form is symmetric. -/
theorem thetaAveragedCartanForm_symm (x y : W) : (F) x y = (F) y x := by
  have h₁ : C.form.form x y = C.form.form y x := C.form.symm.eq x y
  have h₂ : C.form.form (C.thetaRootPairingAut • x) (C.thetaRootPairingAut • y) =
      C.form.form (C.thetaRootPairingAut • y) (C.thetaRootPairingAut • x) :=
    C.form.symm.eq _ _
  rw [C.thetaAveragedCartanForm_apply, C.thetaAveragedCartanForm_apply, h₁, h₂]

private theorem thetaAveragedCartanForm_root_pos (α : Φ) :
    0 < ((F) ((R).root α) ((R).root α)).re := by
  have h := C.restrictedRootCorootScale_pos α
  unfold restrictedRootCorootScale at h
  have hθ : C.thetaRootPairingAut • (R).root α = (R).root (C.thetaRootPerm α) :=
    (C.thetaRootPerm_weight α).symm
  rw [C.thetaAveragedCartanForm_apply, hθ,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num [Complex.ofReal_div]]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  linarith

private theorem reflection_formula (L : LinearMap.BilinForm ℂ W) (α : Φ)
    (h : ∀ x y, L ((R).reflection α x) ((R).reflection α y) = L x y) (x : W) :
    2 * L x ((R).root α) = x ((R).coroot α) * L ((R).root α) ((R).root α) := by
  specialize h x ((R).root α)
  rw [RootPairing.reflection_apply_self, RootPairing.reflection_apply] at h
  change L (x - x ((R).coroot α) • (R).root α) (-(R).root α) = L x ((R).root α) at h
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, map_neg, smul_eq_mul] at h
  linear_combination -h

private def rootNormCoefficient (α : Φ) : ℂ :=
  (F) ((R).root α) ((R).root α) / (B₀) ((R).root α) ((R).root α)

private theorem rootNormCoefficient_real_pos (α : Φ) :
    0 < (C.rootNormCoefficient α).re := by
  have hreal := canonical_rootLength_real (Q := Q) α
  have hpos := canonical_rootLength_pos (Q := Q) α
  unfold rootNormCoefficient
  rw [show (B₀) ((R).root α) ((R).root α) =
    (((B₀) ((R).root α) ((R).root α)).re : ℂ) by exact Complex.ext rfl (by rw [Complex.ofReal_im, hreal])]
  rw [Complex.div_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_div, add_zero, Complex.normSq_ofReal]
  exact div_pos (mul_pos (C.thetaAveragedCartanForm_root_pos α) hpos) (mul_pos hpos hpos)

private theorem thetaAveragedCartanForm_apply_root (α : Φ) (x : W) :
    (F) x ((R).root α) = C.rootNormCoefficient α * (B₀) x ((R).root α) := by
  have ha := reflection_formula (Q := Q) (F) α
    (fun x y ↦ C.thetaAveragedCartanForm_weyl (RootPairing.weylGroup.ofIdx (R) α) x y) x
  have hb := reflection_formula (Q := Q) (B₀) α ((R).rootForm_reflection_reflection_apply α) x
  have hc : (B₀) ((R).root α) ((R).root α) ≠ 0 := fun hz ↦
    (ne_of_gt (canonical_rootLength_pos (Q := Q) α)) (by rw [hz, Complex.zero_re])
  rw [rootNormCoefficient, div_mul_eq_mul_div, eq_div_iff hc]
  linear_combination ((B₀) ((R).root α) ((R).root α) * ha -
    (F) ((R).root α) ((R).root α) * hb) / 2

private theorem rootNormCoefficient_eq_of_pairing_ne_zero (α β : Φ)
    (h : (R).coroot' α ((R).root β) ≠ 0) : C.rootNormCoefficient α = C.rootNormCoefficient β := by
  have hB : (B₀) ((R).root β) ((R).root α) ≠ 0 := by
    intro hz
    have hb := reflection_formula (Q := Q) (B₀) α ((R).rootForm_reflection_reflection_apply α) ((R).root β)
    change 2 * (B₀) ((R).root β) ((R).root α) =
      (R).coroot' α ((R).root β) * (B₀) ((R).root α) ((R).root α) at hb
    rw [hz, mul_zero] at hb
    exact (ne_of_gt (canonical_rootLength_pos (Q := Q) α))
      (by rw [(mul_eq_zero.mp hb.symm).resolve_left h, Complex.zero_re])
  apply mul_right_cancel₀ hB
  calc
    _ = (F) ((R).root β) ((R).root α) := (C.thetaAveragedCartanForm_apply_root α _).symm
    _ = (F) ((R).root α) ((R).root β) := C.thetaAveragedCartanForm_symm _ _
    _ = C.rootNormCoefficient β * (B₀) ((R).root α) ((R).root β) :=
      C.thetaAveragedCartanForm_apply_root β _
    _ = _ := congrArg (C.rootNormCoefficient β * ·) ((R).rootForm_symmetric.eq _ _)

private theorem thetaAveragedCartanForm_eq_sum (x y : W) :
    (F) x y = ∑ α : Φ, C.rootNormCoefficient α * ((R).coroot' α x * (R).coroot' α y) := by
  let q : W →ₗ[ℂ] ℂ := ∑ α : Φ, (C.rootNormCoefficient α * (R).coroot' α x) • (R).coroot' α
  have hq (v : W) : q v = ∑ α : Φ, C.rootNormCoefficient α * ((R).coroot' α x * (R).coroot' α v) := by
    simp only [q, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
  rw [← hq]
  apply LinearMap.congr_fun
  apply LinearMap.ext_on_range (RootPairing.IsRootSystem.span_root_eq_top (P := (R)))
  intro β
  rw [hq, C.thetaAveragedCartanForm_apply_root, (R).rootForm_apply_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  by_cases hz : (R).coroot' α ((R).root β) = 0
  · simp only [hz, mul_zero]
  · rw [C.rootNormCoefficient_eq_of_pairing_ne_zero α β hz]

/-- The full averaged form is nonnegative on weights with real coroot
evaluations. This includes the real span of the full roots. -/
theorem thetaAveragedCartanForm_nonneg (x : W) (hx : ∀ α : Φ, (x ((R).coroot α)).im = 0) :
    0 ≤ ((F) x x).re := by
  rw [C.thetaAveragedCartanForm_eq_sum, Complex.re_sum]
  apply Finset.sum_nonneg
  intro α _
  have hα : ((R).coroot' α x).im = 0 := hx α
  simp only [Complex.mul_re, Complex.mul_im, hα, mul_zero, zero_mul, sub_zero, add_zero]
  exact mul_nonneg (C.rootNormCoefficient_real_pos α).le (mul_self_nonneg _)

private theorem thetaAveragedCartanForm_root_nonneg (x : W) (α : Φ)
    (hx : (x ((R).coroot α)).im = 0) (hα : 0 ≤ (x ((R).coroot α)).re) :
    0 ≤ ((F) ((R).root α) x).re := by
  have h := reflection_formula (Q := Q) (F) α
    (fun x y ↦ C.thetaAveragedCartanForm_weyl (RootPairing.weylGroup.ofIdx (R) α) x y) x
  have hr := congrArg Complex.re h
  rw [C.thetaAveragedCartanForm_symm x ((R).root α)] at hr
  rw [Complex.mul_re, Complex.mul_re, show (2 : ℂ).re = 2 by norm_num,
    show (2 : ℂ).im = 0 by norm_num, hx, zero_mul, zero_mul, sub_zero, sub_zero] at hr
  linarith only [hr, mul_nonneg hα (C.thetaAveragedCartanForm_root_pos α).le]

/-- Restriction to the compact Cartan does not increase the squared norm
of a weight in the real span of the full roots. -/
theorem compactWeight_norm_le_full (x : W) (hx : x ∈ (R).rootSpan ℝ) :
    D.weightForm (x.comp i) (x.comp i) ≤ ((F) x x).re := by
  let y := (x.comp i).comp proj
  have hrest : y.comp i = x.comp i := by
    apply LinearMap.ext
    intro H
    exact congrArg (x.comp i) (C.projectCompact_include H)
  have hy : y ∈ (R).rootSpan ℝ := by
    change (x.comp i).comp proj ∈ (R).rootSpan ℝ
    rw [C.compact_project_weight_eq_mean,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num [Complex.ofReal_div]]
    exact ((R).rootSpan ℝ).smul_mem (1 / 2 : ℝ)
      (((R).rootSpan ℝ).add_mem hx (C.theta_weight_in_rootSpan x hx))
  have hyθ : (σ) • y = y := by
    change (σ) • ((x.comp i).comp proj) = (x.comp i).comp proj
    rw [C.compact_project_weight_eq_mean, smul_comm (σ) (1 / 2 : ℂ)]
    change (1 / 2 : ℂ) • ((σ).weightEquiv (R) (R) (x + (σ) • x)) = _
    rw [map_add]
    change (1 / 2 : ℂ) • ((σ) • x + (σ) • ((σ) • x)) = _
    rw [C.theta_smul_theta_smul, add_comm]
  have hxy := C.thetaAveragedCartanForm_re_eq_compact hx hy hyθ
  have hyy := C.thetaAveragedCartanForm_re_eq_compact hy hy hyθ
  rw [hrest] at hxy hyy
  have hpos := C.thetaAveragedCartanForm_nonneg (x - y)
    (rootSpan_coroot_real (Q := Q) (((R).rootSpan ℝ).sub_mem hx hy))
  simp only [map_sub, LinearMap.sub_apply, Complex.sub_re] at hpos
  rw [C.thetaAveragedCartanForm_symm y x, hxy, hyy] at hpos
  linarith only [hpos]

/-- In the averaged full form, the squared norm of a signed root sum
is at most that of the full positive half-sum. -/
theorem signedFullRootWeight_full_norm_le (ε : Φ → ℝ) (hε : ∀ α, |ε α| ≤ 1) :
    let z := signedFullRootWeight (Q := Q) ε
    ((F) z z).re ≤ ((F) Q.C.rho Q.C.rho).re := by
  let z := signedFullRootWeight (Q := Q) ε
  let q : W →ₗ[ℂ] ℂ := Module.Dual.eval ℂ Q.C.h Q.C.positiveElement
  have hz := signedFullRootWeight_mem_rootSpan (Q := Q) ε
  have hρ : Q.C.rho ∈ (R).rootSpan ℝ := by
    rw [← signedFullRootWeight_positive_eq_rho (Q := Q)]
    exact signedFullRootWeight_mem_rootSpan (Q := Q) _
  obtain ⟨g, hg⟩ := ClassicalFPP.exists_weyl_of_real_coroots (R) Q.C.rootBase z q
    (fun α hα ↦ (Q.C.rootBase_isPos_iff α).mp (Q.C.rootBase.isPos_of_mem_support hα))
    (rootSpan_coroot_real (Q := Q) hz)
  let y := g • z
  have hy := weyl_weight_in_rootSpan (Q := Q) g z hz
  have hdomρ : ∀ α ∈ Q.C.rootBase.support, 0 ≤ ((R).coroot' α Q.C.rho).re := by
    intro α ha
    have h := ClassicalFPP.simple_coroot_complex_halfSum (R) Q.C.rootBase α ha
    rw [show Q.C.rho = (1 / 2 : ℂ) •
        ∑ β ∈ Finset.univ.filter Q.C.rootBase.IsPos, (R).root β by
      unfold PositiveCartan.rho
      congr 1
      exact Finset.sum_congr
        (Finset.filter_congr fun β _ ↦ (Q.C.rootBase_isPos_iff β).symm) (fun _ _ ↦ rfl)]
    rw [h, Complex.one_re]
    exact zero_le_one
  have hb {x : W} (hx : x ∈ (R).rootSpan ℝ)
      (h : ∀ α ∈ Q.C.rootBase.support, 0 ≤ ((R).coroot' α x).re) :
      ∀ α : Φ, Q.C.rootBase.IsPos α → 0 ≤ ((F) ((R).root α) x).re :=
    fun α hα ↦ C.thetaAveragedCartanForm_root_nonneg x α (rootSpan_coroot_real (Q := Q) hx α)
      (ClassicalFPP.pairing_nonneg_of_positive (R) Q.C.rootBase h hα)
  let ε' (α : Φ) := ε (((R).weylGroupToPerm g).symm α)
  have hy' : signedFullRootWeight (Q := Q) ε' = y := (signedFullRootWeight_weyl ε g).symm
  have h1 := C.thetaAveragedCartanForm_signed_le ε' (fun α ↦ hε _) y (hb hy hg)
  have h2 := C.thetaAveragedCartanForm_signed_le ε' (fun α ↦ hε _) Q.C.rho (hb hρ hdomρ)
  rw [hy', signedFullRootWeight_positive_eq_rho] at h1 h2
  change ((F) z z).re ≤ _
  rw [← C.thetaAveragedCartanForm_weyl g z z]
  rw [C.thetaAveragedCartanForm_symm Q.C.rho y] at h1
  exact h1.trans h2

/-- The squared full norm of a sum of distinct positive roots is bounded
by twice its pairing with the full positive half-sum. -/
theorem positiveRootSum_full_norm_le (S : Finset Φ) (hS : ∀ α ∈ S, Q.C.rootBase.IsPos α) :
    let s := ∑ α ∈ S, (R).root α
    ((F) s s).re ≤ 2 * ((F) Q.C.rho s).re := by
  let s := ∑ α ∈ S, (R).root α
  obtain ⟨ε, hε, he⟩ := exists_signedFullRootWeight_eq_rho_sub_positiveRootSum (Q := Q) S hS
  have h := C.signedFullRootWeight_full_norm_le ε hε
  change ((F) (signedFullRootWeight (Q := Q) ε) (signedFullRootWeight (Q := Q) ε)).re ≤ _ at h
  rw [he] at h
  change ((F) (Q.C.rho - s) (Q.C.rho - s)).re ≤ _ at h
  simp only [map_sub, LinearMap.sub_apply, Complex.sub_re] at h
  rw [C.thetaAveragedCartanForm_symm s Q.C.rho] at h
  exact by linarith only [h]

end ClassicalFPP.BottomLayerCartan

