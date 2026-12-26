import ClassicalFPP.LowestTypeChamberGrading
import ClassicalFPP.CompactRootPairingSign
import ClassicalFPP.ActiveLeviWeylChamber
import ClassicalFPP.ParabolicRhoDeformation

noncomputable section

set_option quotPrecheck false

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "Φ" => Q.C.h.root
local notation "R" => Q.C.rootSystem
local notation "b" => Q.C.rootBase
local notation "W" => Module.Dual ℂ Q.C.h
local notation "B₀" => D.weightForm
local notation "g" => fun α : Φ ↦ ((R).root α Q.grading).re
local instance : DecidablePred (b).IsPos := Classical.decPred _
local notation "Ω" => Finset.univ.filter (b).IsPos

private theorem full_positive_halfSum_coroot (α : Φ) (hα : α ∈ (b).support) :
    ((1 / 2 : ℂ) • ∑ β ∈ (Ω), (R).root β : W) ((R).coroot α) = 1 := by
  classical
  exact simple_coroot_complex_halfSum (R) (b) α hα

private theorem restricted_halfSum_extension :
    (C.rho (fun _ ↦ True)).comp C.projectCompact =
      (1 / 2 : ℂ) • ∑ β ∈ (Ω), (R).root β := by
  classical
  have hfix : C.thetaRootPairingAut • Q.C.rho = Q.C.rho := C.rho_comp_thetaCartan
  rw [← C.rho_comp_includeCompact, C.theta_fixed_weight_extension hfix]
  unfold PositiveCartan.rho
  congr 1
  exact Finset.sum_congr
    (Finset.filter_congr fun α _ ↦ (Q.C.rootBase_isPos_iff α).symm) (fun _ _ ↦ rfl)

private theorem weightForm_chamberRho_pos_on_simple (α : Φ) (hα : α ∈ (b).support) :
    0 < B₀ (C.rho (fun _ ↦ True)) (C.root α) := by
  have h := full_positive_halfSum_coroot (Q := Q) α hα
  rw [C.weightForm_root_eq_coroot _ (C.isRealWeight_chamberRho) α
    (by rw [C.restricted_halfSum_extension, h]; simp), C.restricted_halfSum_extension, h]
  simpa using C.restrictedRootCorootScale_pos α

private theorem levi_pairing_le_zero_of_outer_simple
    («λ» : C.Weight) («hλ» : C.Dominant (fun _ ↦ True) «λ»)
    (hq : C.ContainsLambdaAParabolic «λ»)
    (α : Φ) (hα : α ∈ (b).support) (hαg : 0 < (g) α)
    (β : Φ) (hβ : (b).IsPos β) (hβg : (g) β = 0) :
    ((R).root β ((R).coroot α)).re ≤ 0 := by
  have hgrade (γ : Φ) (hγ : (b).IsPos γ) : 0 ≤ (g) γ :=
    hq γ («hλ».2 γ trivial hγ)
  have haux : (b).IsPos β ∧
      ((g) β = 0 → ((R).root β ((R).coroot α)).re ≤ 0) := by
    apply hβ.induction_on_add
    · intro γ hγ
      refine ⟨(b).isPos_of_mem_support hγ, fun hz ↦ ?_⟩
      have hne : γ ≠ α := fun he ↦ hαg.ne' (he ▸ hz)
      have h := (b).pairingIn_le_zero_of_ne hne hγ hα
      change ((R).pairing γ α).re ≤ 0
      rw [← (R).algebraMap_pairingIn ℤ]
      simpa using h
    · intro γ δ ε he hγ hδ
      have hδpos := (b).isPos_of_mem_support hδ
      refine ⟨hγ.1.add hδpos he, fun hz ↦ ?_⟩
      have hg := congrArg (fun a : W ↦ (a Q.grading).re) he
      change (g) ε = (g) γ + (g) δ at hg
      have hγg : (g) γ = 0 := by linarith [hgrade γ hγ.1, hgrade δ hδpos]
      have hδg : (g) δ = 0 := by linarith
      have hne : δ ≠ α := fun he ↦ hαg.ne' (he ▸ hδg)
      have hδp := (b).pairingIn_le_zero_of_ne hne hδ hα
      have hδp' : ((R).root δ ((R).coroot α)).re ≤ 0 := by
        change ((R).pairing δ α).re ≤ 0
        rw [← (R).algebraMap_pairingIn ℤ]
        simpa using hδp
      rw [he, LinearMap.add_apply, Complex.add_re]
      exact add_nonpos (hγ.2 hγg) hδp'
  exact haux.2 hβg

private theorem restricted_levi_pairing_le_zero_of_outer_simple
    («λ» : C.Weight) («hλ» : C.Dominant (fun _ ↦ True) «λ»)
    (hq : C.ContainsLambdaAParabolic «λ»)
    (α : Φ) (hα : α ∈ (b).support) (hαg : 0 < (g) α)
    (β : Φ) (hβ : (b).IsPos β) (hβg : (g) β = 0) :
    B₀ (C.root β) (C.root α) ≤ 0 := by
  have hp := C.levi_pairing_le_zero_of_outer_simple «λ» «hλ» hq α hα hαg β hβ hβg
  have hβ' : (g) (C.thetaRootPerm β) = 0 := by
    change ((C.thetaRootPerm β).1 Q.grading).re = 0
    rw [C.thetaRootPerm_grade]
    exact hβg
  have hp' := C.levi_pairing_le_zero_of_outer_simple «λ» «hλ» hq α hα hαg
    (C.thetaRootPerm β) ((C.thetaRootPerm_isPos_iff β).mpr hβ) hβ'
  rw [C.weightForm_root_eq_coroot _ (C.isRealWeight_root β) α
      (C.root_comp_projectCompact_coroot_real β α), C.root_comp_projectCompact]
  apply mul_nonpos_of_nonneg_of_nonpos (C.restrictedRootCorootScale_pos α).le
  rw [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (add_nonpos hp hp')

/-- The half-sum of the radical roots is dominant, and it pairs
strictly positively with each positive root outside the Levi. -/
theorem weightForm_rhoU_nonneg_of_isPos
    (α : Φ) (hα : (b).IsPos α) :
    0 ≤ B₀ (Q.rhoU.comp C.includeCompact) (C.root α) ∧
      (0 < (g) α → 0 < B₀ (Q.rhoU.comp C.includeCompact) (C.root α)) := by
  rcases (Q.adapted α hα).eq_or_lt with hz | hp
  · rw [C.weightForm_rhoU_root_eq_zero α hz.symm]
    exact ⟨le_rfl, fun h ↦ False.elim (h.ne hz)⟩
  · have hr := C.realWeight_extension_coroot_real _ C.isRealWeight_rhoU α
    have he := C.weightForm_root_eq_coroot _ C.isRealWeight_rhoU α hr
    rw [C.rhoU_comp_compact_projection] at he
    have hpos : 0 < B₀ (Q.rhoU.comp C.includeCompact) (C.root α) := by
      rw [he]
      exact mul_pos (C.restrictedRootCorootScale_pos α) (Q.rhoU_radical_coroot_pos ⟨α, hp⟩)
    exact ⟨hpos.le, fun _ ↦ hpos⟩

set_option maxHeartbeats 1700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The determinant shift of a Levi chamber packet weight has the
prescribed ambient \(\lambda_a\) parameter. Its compact parameter shifted
by twice the compact half-sum is strictly dominant on the positive
roots outside the Levi. -/
theorem isLambdaA_of_leviLambdaA_of_weightShift (ξ μ «λ» : C.Weight)
    (hξ : C.IsLeviLambdaA ξ («λ» - Q.rhoU.comp C.includeCompact))
    (hshift : μ = ξ + C.noncompactShift)
    («hλ» : C.Dominant (fun _ ↦ True) «λ») (hq : C.ContainsLambdaAParabolic «λ») :
    C.IsLambdaA μ «λ» ∧
      (∀ α : Φ, 0 < (g) α → 0 < B₀ (μ + 2 • D.rho) (C.root α)) ∧
      ∀ α : Φ, α ∈ (b).support → 0 < (g) α →
        B₀ (C.rho (fun _ ↦ True)) (C.root α) < B₀ (μ + 2 • D.rho) (C.root α) := by
  let x := μ + 2 • D.rho
  let y := ξ + 2 • C.leviRhoCompact
  let ρ := C.rho (fun _ ↦ True)
  let ω := Q.rhoU.comp C.includeCompact
  have hxy : x = y + 2 • ω := by
    rw [show y = x - 2 • ω from C.shifted_compact_weight_eq μ ξ hshift, sub_add_cancel]
  have hreal : C.IsRealWeight x := by
    have hy : y ∈ C.realWeightSpace := hξ.1.1
    have hω : ω ∈ C.realWeightSpace := C.isRealWeight_rhoU
    change x ∈ C.realWeightSpace
    exact hxy.symm ▸ (C.realWeightSpace).add_mem hy ((C.realWeightSpace).nsmul_mem hω 2)
  have hproj := C.isProjection_of_leviLambdaA_of_weightShift ξ μ «λ» hξ hshift «hλ» hq
  have hgrade (α : Φ) (hα : (b).IsPos α) : 0 ≤ (g) α := hq α («hλ».2 α trivial hα)
  have hlevi (α : Φ) (hα : (b).IsPos α) (ha : (g) α = 0) :
      0 ≤ B₀ x (C.root α) := by
    let A : C.Weight →ₗ[ℝ] ℝ := LinearMap.flip (D.weightForm) (C.root α)
    have hω : A ω = 0 := C.weightForm_rhoU_root_eq_zero α ha
    have he : A x = A y := by
      calc
        A x = A (y + 2 • ω) := congrArg A hxy
        _ = A y := by rw [map_add, map_nsmul, hω, nsmul_zero, add_zero]
    change 0 ≤ A x
    exact he.symm ▸ hξ.1.2 α ha hα
  have houter (α : Φ) (hα : α ∈ (b).support) (ha : 0 < (g) α) :
      B₀ ρ (C.root α) < B₀ x (C.root α) := by
    have hr := C.weightForm_residual_nonpos_of_active_walls (x - ρ) «λ» (-C.root α)
      hproj (by
        intro T Y hY
        rw [LinearMap.neg_apply, Complex.neg_im, C.isRealWeight_root α T Y hY, neg_zero])
      (by
        intro β hβ hzero
        have hβg : (g) β = 0 := by
          apply le_antisymm _ (hgrade β hβ)
          by_contra! hn
          exact (ne_of_gt (C.weightForm_lambdaA_pos_of_positive_grading «λ» «hλ» hq β hn)) hzero
        rw [map_neg, LinearMap.neg_apply, neg_nonneg, D.symmetric.eq]
        exact C.restricted_levi_pairing_le_zero_of_outer_simple «λ» «hλ» hq α hα ha β hβ hβg)
    have «hλpos» := C.weightForm_lambdaA_pos_of_positive_grading «λ» «hλ» hq α ha
    simp only [LinearMap.map_neg, LinearMap.map_sub, LinearMap.neg_apply, LinearMap.sub_apply] at hr
    linarith
  have hsimple (α : Φ) (hα : α ∈ (b).support) (ha : 0 < (g) α) :
      0 < B₀ x (C.root α) :=
    (C.weightForm_chamberRho_pos_on_simple α hα).trans (houter α hα ha)
  have hfull (α : Φ) (hα : (b).IsPos α) :
      0 ≤ B₀ x (C.root α) ∧
        (0 < (g) α → 0 < B₀ x (C.root α)) := by
    apply hα.induction_on_add
    · intro β hβ
      have hp := (b).isPos_of_mem_support hβ
      refine ⟨?_, hsimple β hβ⟩
      rcases (hgrade β hp).eq_or_lt with he | hlt
      · exact hlevi β hp he.symm
      · exact (hsimple β hβ hlt).le
    · intro β γ δ he hβ hγ
      have hp := (b).isPos_of_mem_support hγ
      have hc : C.root δ = C.root β + C.root γ := by
        exact congrArg (fun a : W ↦ a.comp C.includeCompact) he
      have hg := congrArg (fun a : W ↦ (a Q.grading).re) he
      change (g) δ = (g) β + (g) γ at hg
      have hγ₀ : 0 ≤ B₀ x (C.root γ) := by
        rcases (hgrade γ hp).eq_or_lt with hz | hz
        · exact hlevi γ hp hz.symm
        · exact (hsimple γ hγ hz).le
      rw [hc, map_add]
      refine ⟨add_nonneg hβ.1 hγ₀, fun hd ↦ ?_⟩
      by_cases hβg : 0 < (g) β
      · exact add_pos_of_pos_of_nonneg (hβ.2 hβg) hγ₀
      · exact add_pos_of_nonneg_of_pos hβ.1 (hsimple γ hγ (by linarith))
  exact ⟨⟨⟨hreal, fun α _ ha ↦ (hfull α ha).1⟩, hproj⟩,
    (fun α ha ↦ (hfull α (C.isPos_of_positive_grading «λ» «hλ» hq α ha)).2 ha), houter⟩

set_option maxHeartbeats 1400000 in
/-- Every full coroot of the nilradical evaluates strictly above one on
the determinant-shifted compact parameter plus twice the compact
half-sum. -/
theorem shifted_compactParameter_radical_coroot_gt_one (ξ μ «λ» : C.Weight)
    (hξ : C.IsLeviLambdaA ξ («λ» - Q.rhoU.comp C.includeCompact))
    (hshift : μ = ξ + C.noncompactShift)
    («hλ» : C.Dominant (fun _ ↦ True) «λ») (hq : C.ContainsLambdaAParabolic «λ»)
    (α : Φ) (hα : 0 < (g) α) :
    1 < (((μ + 2 • D.rho).comp C.projectCompact) ((R).coroot α)).re := by
  let x := μ + 2 • D.rho
  let X := x.comp C.projectCompact
  let r (β : Φ) := (Q.rhoU ((R).coroot β)).re
  let f (β : Φ) := (X ((R).coroot β)).re
  obtain ⟨hx, _, hs⟩ := C.isLambdaA_of_leviLambdaA_of_weightShift ξ μ «λ» hξ hshift «hλ» hq
  have he (β : Φ) : B₀ x (C.root β) = C.restrictedRootCorootScale β * f β :=
    C.weightForm_root_eq_coroot _ hx.1.1 β (C.realWeight_extension_coroot_real _ hx.1.1 β)
  have hf (β : Φ) (hβ : (b).IsPos β) : 0 ≤ f β :=
    nonneg_of_mul_nonneg_right (he β ▸ hx.1.2 β trivial hβ)
      (C.restrictedRootCorootScale_pos β)
  have hr (β : Φ) (hβ : (b).IsPos β) : 0 ≤ r β := by
    rcases (hq β («hλ».2 β trivial hβ)).eq_or_lt with hz | hz
    · exact (Q.rhoU_levi_coroot_real_zero β hz.symm).ge
    · exact (Q.rhoU_radical_coroot_pos ⟨β, hz⟩).le
  have hsimple (β : Φ) (hβ : β ∈ (b).support) (hrβ : 0 < r β) : 1 < f β := by
    have hgβ : 0 < (g) β := by
      rcases (hq β («hλ».2 β trivial ((b).isPos_of_mem_support hβ))).eq_or_lt with hz | hp
      · exact False.elim (hrβ.ne' (Q.rhoU_levi_coroot_real_zero β hz.symm))
      · exact hp
    have h := hs β hβ hgβ
    have hρ := C.weightForm_root_eq_coroot _ C.isRealWeight_chamberRho β
      (C.realWeight_extension_coroot_real _ C.isRealWeight_chamberRho β)
    rw [C.restricted_halfSum_extension, full_positive_halfSum_coroot (Q := Q) β hβ,
      Complex.one_re, mul_one] at hρ
    rw [he β, hρ] at h
    by_contra! hle
    have hh := mul_le_mul_of_nonneg_left hle (C.restrictedRootCorootScale_pos β).le
    rw [mul_one] at hh
    exact h.not_ge hh
  have hαpos := C.isPos_of_positive_grading «λ» «hλ» hq α hα
  have hαflip := (RootPairing.Base.isPos_flip_iff (R) (b) α).2 hαpos
  have haux : (b).flip.IsPos α ∧ (0 < r α → 1 < f α) := by
    apply hαflip.induction_on_add
    · intro β hβ
      exact ⟨(b).flip.isPos_of_mem_support hβ, hsimple β hβ⟩
    · intro β γ δ hδ hβ hγ
      have hγpos := (b).flip.isPos_of_mem_support hγ
      refine ⟨hβ.1.add hγpos hδ, fun hp ↦ ?_⟩
      have heval (ν : W) : (ν ((R).coroot δ)).re =
          (ν ((R).coroot β)).re + (ν ((R).coroot γ)).re := by
        change (R).coroot δ = (R).coroot β + (R).coroot γ at hδ
        rw [hδ, map_add, Complex.add_re]
      have hβpos := (RootPairing.Base.isPos_flip_iff (R) (b) β).1 hβ.1
      have hγpos' := (RootPairing.Base.isPos_flip_iff (R) (b) γ).1 hγpos
      have hg : r δ = r β + r γ := heval Q.rhoU
      have hh : f δ = f β + f γ := heval X
      rw [hh]
      by_cases hβr : 0 < r β
      · linarith [hβ.2 hβr, hf γ hγpos']
      · have hγr : 0 < r γ := by linarith
        linarith [hsimple γ hγ hγr, hf β hβpos]
  exact haux.2 (Q.rhoU_radical_coroot_pos ⟨α, hα⟩)

end ClassicalFPP.BottomLayerCartan
