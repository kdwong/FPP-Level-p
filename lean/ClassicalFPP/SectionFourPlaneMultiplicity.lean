import ClassicalFPP.SectionFourPlaneDerived

/-! The complete space of Cartan- and reflection-equivariant fibre maps. -/

noncomputable section
open LieModule Module

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

variable {U D : Type*} [AddCommGroup U] [Module ℂ U]
  [LieRingModule compactLie U] [LieModule ℂ compactLie U]
  [AddCommGroup D] [Module ℂ D] [LieRingModule planeLie D] [LieModule ℂ planeLie D]

def IsPlaneReflectionEvaluation (RU : U ≃ₗ[ℂ] U) (RD : D ≃ₗ[ℂ] D) (φ : U →ₗ[ℂ] D) : Prop :=
  ∀ u, φ (RU u) = RD (φ u)

def planeJointIntertwiners (RU : U ≃ₗ[ℂ] U) (RD : D ≃ₗ[ℂ] D) : Submodule ℂ (U →ₗ[ℂ] D) where
  carrier := {φ | IsPlaneCartanEvaluation φ ∧ IsPlaneReflectionEvaluation RU RD φ}
  zero_mem' := by constructor <;> intro u <;> simp
  add_mem' := by
    intro f g hf hg
    constructor
    · intro u
      simp only [LinearMap.add_apply, hf.1 u, hg.1 u, lie_add, smul_add]
    · intro u
      simp only [LinearMap.add_apply, hf.2 u, hg.2 u, map_add]
  smul_mem' := by
    intro c f hf
    constructor
    · intro u
      simp only [LinearMap.smul_apply, hf.1 u, lie_smul, smul_smul]
      module
    · intro u
      simp only [LinearMap.smul_apply, hf.2 u, map_smul]

theorem plane_fiber_positive_eigenline (k : ℝ) (hk : 0 < k) (vp vm : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-(k : ℂ)))
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-(k : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤)
    (w : D) (hw : ⁅planeH, w⁆ = (k : ℂ) • w) : w ∈ Submodule.span ℂ {vp} := by
  have he := spanning_eigenline (LieModule.toEnd ℂ planeLie D planeH)
    (extremalStrings planeE planeF vp vm) (extremalWeights k) (extremalWeights_injective k hk)
    (extremalStrings_eigenvectors plane_sl2 k vp vm Pp Pm)
    (extremalStrings_span plane_sl2 plane_sl2_spans k vp vm Pp Pm hgen)
    (Sum.inl 0) w (by simpa [extremalWeights] using hw)
  simpa only [extremalStrings, Sum.elim_inl, pow_zero, Module.End.one_apply] using he

theorem targetMap_positive_weight (φ : U →ₗ[ℂ] D) (hφ : IsPlaneCartanEvaluation φ)
    (k : ℕ) (v : U) (P : compact_sl2.HasPrimitiveVectorWith v (2 * ((k : ℂ) + 1))) :
    ⁅planeH, φ ⁅loweringF, v⁆⁆ = (k : ℂ) • φ ⁅loweringF, v⁆ := by
  simpa using planeEvaluation_lowering_eigenvector φ hφ ((k : ℂ) + 1) v P 1

variable [Module.Finite ℂ U] [LieModule.IsIrreducible ℂ compactLie U]

/-- Only the two original overlap weights can have nonzero images in
the fibre; every other lowering position maps to zero. -/
theorem targetMap_zero_off_overlap (φ : U →ₗ[ℂ] D) (hφ : IsPlaneCartanEvaluation φ)
    (k : ℕ) (v : U) (P : compact_sl2.HasPrimitiveVectorWith v (2 * ((k : ℂ) + 1)))
    (vp vm : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-((k : ℝ) : ℂ)))
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-((k : ℝ) : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤)
    (n : ℕ) (hn1 : n ≠ 1) (hnm : n ≠ 2 * k + 1) :
    φ (((LieModule.toEnd ℂ compactLie U loweringF) ^ n) v) = 0 := by
  by_cases hn : n ≤ 2 * (k + 1)
  · by_contra hne
    obtain ⟨i, hi⟩ := spanning_eigenvalue_mem (LieModule.toEnd ℂ planeLie D planeH)
      (extremalStrings planeE planeF vp vm) (extremalWeights (k : ℝ))
      (extremalStrings_eigenvectors plane_sl2 (k : ℝ) vp vm Pp Pm)
      (extremalStrings_span plane_sl2 plane_sl2_spans (k : ℝ) vp vm Pp Pm hgen)
      ((k : ℂ) + 1 - (n : ℂ)) _ hne
      (planeEvaluation_lowering_eigenvector φ hφ ((k : ℂ) + 1) v P n)
    rcases i with m | m
    · have hr := congrArg Complex.re hi
      norm_num [extremalWeights] at hr
      have hm0 : m = 0 := by
        by_contra hm
        have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        linarith [Nat.cast_nonneg (α := ℝ) n]
      subst m
      norm_num at hr
      have hnR : (n : ℝ) = 1 := by linarith
      exact hn1 (by exact_mod_cast hnR)
    · have hr := congrArg Complex.re hi
      norm_num [extremalWeights] at hr
      have hnR : (n : ℝ) ≤ 2 * ((k : ℝ) + 1) := by exact_mod_cast hn
      have hm0 : m = 0 := by
        by_contra hm
        have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        linarith
      subst m
      norm_num at hr
      have hneR : (n : ℝ) = 2 * (k : ℝ) + 1 := by linarith
      exact hnm (by exact_mod_cast hneR)
  · have PN : compact_sl2.HasPrimitiveVectorWith v ((2 * (k + 1) : ℕ) : ℂ) := by simpa using P
    rw [highest_string_zero_of_gt (2 * (k + 1)) v PN n (Nat.lt_of_not_ge hn), map_zero]

/-- Reflection relates the negative overlap line to the positive one,
so a joint intertwiner vanishing on the positive line is zero. -/
theorem jointTargetMap_zero_of_positive_zero (φ : U →ₗ[ℂ] D)
    (hφ : IsPlaneCartanEvaluation φ) (RU : U ≃ₗ[ℂ] U) (RD : D ≃ₗ[ℂ] D)
    (hRU : ∀ u, RU ⁅cartanH, u⁆ = -⁅cartanH, RU u⁆)
    (hRφ : IsPlaneReflectionEvaluation RU RD φ)
    (k : ℕ) (v : U) (P : compact_sl2.HasPrimitiveVectorWith v (2 * ((k : ℂ) + 1)))
    (vp vm : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-((k : ℝ) : ℂ)))
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-((k : ℝ) : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤)
    (hpos : φ ⁅loweringF, v⁆ = 0) : φ = 0 := by
  have PN : compact_sl2.HasPrimitiveVectorWith v ((2 * (k + 1) : ℕ) : ℂ) := by simpa using P
  have hu : ⁅loweringF, v⁆ ≠ 0 := by
    simpa using PN.pow_toEnd_f_ne_zero_of_eq_nat (i := 1) rfl (by omega)
  have hRu : RU ⁅loweringF, v⁆ ≠ 0 := by
    intro he
    exact hu (RU.injective (he.trans RU.map_zero.symm))
  have hHu : ⁅cartanH, ⁅loweringF, v⁆⁆ = (2 * (k : ℂ)) • ⁅loweringF, v⁆ := by
    convert P.lie_h_pow_toEnd_f 1 using 1 <;> simp <;> congr 1 <;> ring
  have hHR : ⁅cartanH, RU ⁅loweringF, v⁆⁆ = -(2 * (k : ℂ)) • RU ⁅loweringF, v⁆ := by
    have he := hRU ⁅loweringF, v⁆
    rw [hHu, map_smul] at he
    apply neg_injective
    simpa only [neg_smul, neg_neg] using he.symm
  have hspan := Sl2Spectrum.highest_string_span compact_sl2 compact_sl2_spans
    (2 * ((k : ℂ) + 1)) v P
  have hcycle := Sl2Spectrum.highest_string_lieSpan compact_sl2 compact_sl2_spans
    (2 * ((k : ℂ) + 1)) v P
  have hmem : RU ⁅loweringF, v⁆ ∈ LieSubmodule.lieSpan ℂ compactLie {v} := by
    change RU ⁅loweringF, v⁆ ∈ (LieSubmodule.lieSpan ℂ compactLie {v}).toSubmodule
    rw [← hcycle, hspan]
    trivial
  have hline := eigenline_in_lieSpan (2 * ((k : ℂ) + 1)) v P (2 * k + 1)
    (RU ⁅loweringF, v⁆) hmem (by convert hHR using 1 <;> push_cast <;> congr 1 <;> ring)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hline
  have ha0 : a ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at ha
    exact hRu ha.symm
  have hRzero : φ (RU ⁅loweringF, v⁆) = 0 := by rw [hRφ, hpos, map_zero]
  have hnegative : φ (((LieModule.toEnd ℂ compactLie U loweringF) ^ (2 * k + 1)) v) = 0 := by
    have he := congrArg φ ha
    rw [map_smul, hRzero] at he
    exact (smul_eq_zero.mp he).resolve_left ha0
  apply LinearMap.ext
  intro w
  change φ w = 0
  have hw : w ∈ Submodule.span ℂ (Set.range (fun n : ℕ ↦
      ((LieModule.toEnd ℂ compactLie U loweringF) ^ n) v)) := by rw [hspan]; trivial
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨n, rfl⟩ := hw
    by_cases hn1 : n = 1
    · subst n
      simpa using hpos
    · by_cases hnm : n = 2 * k + 1
      · subst n
        exact hnegative
      · exact targetMap_zero_off_overlap φ hφ k v P vp vm Pp Pm hgen n hn1 hnm
  | zero => exact map_zero _
  | add x y hx hy ihx ihy => simp only [map_add, ihx, ihy, add_zero]
  | smul c x hx ih => simp only [map_smul, ih, smul_zero]

theorem jointTargetMap_scalar (RU : U ≃ₗ[ℂ] U) (RD : D ≃ₗ[ℂ] D)
    (hRU : ∀ u, RU ⁅cartanH, u⁆ = -⁅cartanH, RU u⁆)
    (k : ℕ) (hk : 0 < k) (v : U)
    (P : compact_sl2.HasPrimitiveVectorWith v (2 * ((k : ℂ) + 1))) (vp vm : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-((k : ℝ) : ℂ)))
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-((k : ℝ) : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤)
    (ψ : U →ₗ[ℂ] D) (hψ : ψ ∈ planeJointIntertwiners RU RD) (hψ0 : ψ ⁅loweringF, v⁆ ≠ 0)
    (f : U →ₗ[ℂ] D) (hf : f ∈ planeJointIntertwiners RU RD) : ∃ c : ℂ, f = c • ψ := by
  have hfp := plane_fiber_positive_eigenline (k : ℝ) (by exact_mod_cast hk) vp vm Pp Pm hgen
    (f ⁅loweringF, v⁆) (by simpa using targetMap_positive_weight f hf.1 k v P)
  have hψp := plane_fiber_positive_eigenline (k : ℝ) (by exact_mod_cast hk) vp vm Pp Pm hgen
    (ψ ⁅loweringF, v⁆) (by simpa using targetMap_positive_weight ψ hψ.1 k v P)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hfp
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hψp
  have hb0 : b ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hb
    exact hψ0 hb.symm
  let c := a / b
  have hpos : (f - c • ψ) ⁅loweringF, v⁆ = 0 := by
    change f ⁅loweringF, v⁆ - c • ψ ⁅loweringF, v⁆ = 0
    rw [← ha, ← hb, smul_smul]
    simp [c, div_mul_cancel₀ _ hb0]
  have hg : f - c • ψ ∈ planeJointIntertwiners RU RD :=
    (planeJointIntertwiners RU RD).sub_mem hf ((planeJointIntertwiners RU RD).smul_mem c hψ)
  have hz := jointTargetMap_zero_of_positive_zero (f - c • ψ) hg.1 RU RD hRU hg.2
    k v P vp vm Pp Pm hgen hpos
  exact ⟨c, sub_eq_zero.mp hz⟩

theorem jointTargetMap_finrank_one (RU : U ≃ₗ[ℂ] U) (RD : D ≃ₗ[ℂ] D)
    (hRU : ∀ u, RU ⁅cartanH, u⁆ = -⁅cartanH, RU u⁆)
    (k : ℕ) (hk : 0 < k) (v : U)
    (P : compact_sl2.HasPrimitiveVectorWith v (2 * ((k : ℂ) + 1))) (vp vm : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-((k : ℝ) : ℂ)))
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-((k : ℝ) : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤)
    (ψ : U →ₗ[ℂ] D) (hψ : ψ ∈ planeJointIntertwiners RU RD) (hψ0 : ψ ⁅loweringF, v⁆ ≠ 0) :
    Module.finrank ℂ (planeJointIntertwiners RU RD) = 1 := by
  have hspace : planeJointIntertwiners RU RD = Submodule.span ℂ {ψ} := by
    apply le_antisymm
    · intro f hf
      obtain ⟨c, rfl⟩ := jointTargetMap_scalar RU RD hRU k hk v P vp vm Pp Pm hgen ψ hψ hψ0 f hf
      exact (Submodule.span ℂ {ψ}).smul_mem c (Submodule.mem_span_singleton_self ψ)
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hψ)
  rw [hspace]
  apply finrank_span_singleton
  intro hz
  apply hψ0
  rw [hz, LinearMap.zero_apply]

end ClassicalFPP.SectionFour.RealPlane
