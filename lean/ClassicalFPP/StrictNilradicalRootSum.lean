import ClassicalFPP.ActiveLeviWeylChamber
import ClassicalFPP.FullCartanRootNorm

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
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
local notation "W" => Module.Dual ℂ Q.C.h
local notation "F" => C.thetaAveragedCartanForm
local notation "i" => C.includeCompact
local notation "pair" => D.weightForm

private theorem extended_restrictedWeight_coroot (x : W) (α : Φ) :
    (((x.comp i).comp C.projectCompact) ((R).coroot α)) =
      (1 / 2 : ℂ) * (x ((R).coroot α) + x ((R).coroot (C.thetaRootPerm α))) := by
  rw [C.compact_project_weight_eq_mean, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
  change _ * (_ + x (C.thetaCartan ((R).coroot α))) = _
  rw [C.thetaCartan_coroot]

set_option maxHeartbeats 2200000 in
/-- Subtracting a nonempty sum of distinct full nilradical roots, restricted
to the compact Cartan, strictly decreases the squared norm of the dominant
weight used in the chamber projection. -/
theorem sub_nilradicalRootSum_norm_lt (v lambdaA : C.Weight)
    (hv : C.Dominant (fun _ ↦ True) v)
    (hp : C.IsProjection (fun _ ↦ True) (v - Q.C.rho.comp i) lambdaA)
    (hq : C.ContainsLambdaAParabolic lambdaA) (S : Finset Φ) (hS : S.Nonempty)
    (hgrade : ∀ α ∈ S, 0 < (α.1 Q.grading).re) :
    let sc := ∑ α ∈ S, C.root α
    pair (v - sc) (v - sc) < pair v v := by
  classical
  let s : W := ∑ α ∈ S, (R).root α
  have hs : s ∈ (R).rootSpan ℝ :=
    Submodule.sum_mem _ fun α _ ↦ Submodule.subset_span ⟨α, rfl⟩
  obtain ⟨g, hg, hcost, hanti⟩ := C.exists_activeWeyl_antidominant lambdaA v hq hv s hs
  let e := ((R).weylGroupToPerm g).toEmbedding
  let S' := S.map e
  let t := g • s
  have ht : t ∈ (R).rootSpan ℝ := weyl_weight_in_rootSpan (Q := Q) g s hs
  have htS : t = ∑ α ∈ S', (R).root α := by
    change (g.val.weightEquiv (R) (R)) (∑ α ∈ S, (R).root α) = _
    rw [map_sum, Finset.sum_map]
    exact Finset.sum_congr rfl fun α _ ↦ (R).weylGroup_apply_root g α
  have hgt : ∀ α ∈ S', 0 < (α.1 Q.grading).re := by
    intro α ha
    obtain ⟨β, hb, rfl⟩ := Finset.mem_map.mp ha
    change 0 < ((((R).weylGroupToPerm g) β).1 Q.grading).re
    rw [hg]
    exact hgrade β hb
  have hpos : ∀ α ∈ S', Q.C.rootBase.IsPos α :=
    fun α ha ↦ C.isPos_of_positive_grading lambdaA hp.1 hq α (hgt α ha)
  have hsc : s.comp i = ∑ α ∈ S, C.root α := by
    ext H
    simp only [s, BottomLayerCartan.root, LinearMap.comp_apply, LinearMap.sum_apply]
  have htc : t.comp i = ∑ α ∈ S', C.root α := by
    rw [htS]
    ext H
    simp only [BottomLayerCartan.root, LinearMap.comp_apply, LinearMap.sum_apply]
  have hLambda : 0 < pair lambdaA (t.comp i) := by
    rw [htc, map_sum]
    exact Finset.sum_pos
      (fun α ha ↦ C.weightForm_lambdaA_pos_of_positive_grading lambdaA hp.1 hq α (hgt α ha))
      hS.map
  have htreal := C.rootSpan_restrict_real ht
  have hnegReal : C.IsRealWeight (-(t.comp i)) := by
    intro H Y hY
    rw [LinearMap.neg_apply, Complex.neg_im, htreal H Y hY, neg_zero]
  have hwalls (α : Φ) (hα : Q.C.rootBase.IsPos α) (ha : pair lambdaA (C.root α) = 0) :
      0 ≤ pair (-(t.comp i)) (C.root α) := by
    have hθ := hanti (C.thetaRootPerm α) ((C.thetaRootPerm_isPos_iff α).mpr hα)
      (by rw [C.root_thetaRootPerm, ha])
    have hα' := hanti α hα ha
    have hre (β : Φ) := rootSpan_coroot_real (Q := Q) ht β
    have hExt := C.extended_restrictedWeight_coroot t α
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num [Complex.ofReal_div]] at hExt
    have him : ((((t.comp i).comp C.projectCompact) ((R).coroot α))).im = 0 := by
      simp only [hExt, Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        hre, add_zero, mul_zero, zero_mul]
    have hle : ((((t.comp i).comp C.projectCompact) ((R).coroot α))).re ≤ 0 := by
      rw [hExt, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (add_nonpos hα' hθ)
    rw [map_neg, LinearMap.neg_apply, neg_nonneg, C.weightForm_root_eq_coroot _ htreal α him]
    exact mul_nonpos_of_nonneg_of_nonpos (C.restrictedRootCorootScale_pos α).le hle
  have hres := C.weightForm_residual_nonpos_of_active_walls _ lambdaA (-(t.comp i)) hp hnegReal hwalls
  simp only [map_neg, neg_nonpos, map_sub, LinearMap.sub_apply] at hres
  have hnorm := C.compactWeight_norm_le_full s hs
  have htNorm := C.positiveRootSum_full_norm_le S' hpos
  change ((F) (∑ α ∈ S', (R).root α) (∑ α ∈ S', (R).root α)).re ≤ _ at htNorm
  rw [← htS] at htNorm
  have hρ : Q.C.rho ∈ (R).rootSpan ℝ := by
    rw [← signedFullRootWeight_positive_eq_rho (Q := Q)]
    exact signedFullRootWeight_mem_rootSpan (Q := Q) _
  rw [C.thetaAveragedCartanForm_symm Q.C.rho t,
    C.thetaAveragedCartanForm_re_eq_compact ht hρ (C.rho_comp_thetaCartan),
    show pair (t.comp i) (Q.C.rho.comp i) = pair (Q.C.rho.comp i) (t.comp i) from D.symmetric.eq _ _] at htNorm
  rw [← C.thetaAveragedCartanForm_weyl g s s] at hnorm
  change pair (s.comp i) (s.comp i) ≤ ((F) t t).re at hnorm
  change pair v (t.comp i) ≤ pair v (s.comp i) at hcost
  change pair (v - ∑ α ∈ S, C.root α) (v - ∑ α ∈ S, C.root α) < _
  rw [← hsc]
  simp only [map_sub, LinearMap.sub_apply]
  rw [show pair (s.comp i) v = pair v (s.comp i) from D.symmetric.eq _ _]
  linarith only [hnorm, htNorm, hLambda, hres, hcost]

/-- The strict norm bound at the projected parameter associated with a
compact highest weight. -/
theorem sub_nilradicalRootSum_lowestNorm_lt (μ lambdaA : C.Weight)
    (hlambda : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA)
    (S : Finset Φ) (hS : S.Nonempty) (hgrade : ∀ α ∈ S, 0 < (α.1 Q.grading).re) :
    let v := μ + 2 • D.rho
    let sc := ∑ α ∈ S, C.root α
    pair (v - sc) (v - sc) < pair v v := by
  apply C.sub_nilradicalRootSum_norm_lt _ lambdaA hlambda.1 _ hq S hS hgrade
  rw [C.rho_comp_includeCompact]
  exact hlambda.2

end ClassicalFPP.BottomLayerCartan
