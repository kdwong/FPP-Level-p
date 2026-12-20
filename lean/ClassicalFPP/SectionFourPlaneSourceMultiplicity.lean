import ClassicalFPP.SectionFourPlaneSourceMap

/-! Multiplicity one for the source fibre intertwiner at the two extremal circle weights. -/

noncomputable section
open LieModule Module

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

variable {U D : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
  [LieRingModule compactLie U] [LieModule ℂ compactLie U]
  [LieModule.IsIrreducible ℂ compactLie U]
  [AddCommGroup D] [Module ℂ D] [LieRingModule planeLie D] [LieModule ℂ planeLie D]

theorem sourceMap_zero_off_overlap (φ : U →ₗ[ℂ] D) (hφ : IsPlaneCartanEvaluation φ)
    (k : ℕ) (v : U) (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ)))
    (vp vm : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-(k : ℂ)))
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-(k : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤)
    (n : ℕ) (hn0 : n ≠ 0) (hnm : n ≠ 2 * k) :
    φ (((LieModule.toEnd ℂ compactLie U loweringF) ^ n) v) = 0 := by
  by_cases hn : n ≤ 2 * k
  · by_contra hne
    obtain ⟨i, hi⟩ := spanning_eigenvalue_mem (LieModule.toEnd ℂ planeLie D planeH)
      (extremalStrings planeE planeF vp vm) (extremalWeights (k : ℝ))
      (extremalStrings_eigenvectors plane_sl2 (k : ℝ) vp vm Pp Pm)
      (extremalStrings_span plane_sl2 plane_sl2_spans (k : ℝ) vp vm Pp Pm hgen)
      ((k : ℂ) - (n : ℂ)) _ hne
      (planeEvaluation_lowering_eigenvector φ hφ (k : ℂ) v P n)
    rcases i with m | m
    · have hr := congrArg Complex.re hi
      norm_num [extremalWeights] at hr
      have hnR : (n : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
      exact hn0 (by exact_mod_cast hnR)
    · have hr := congrArg Complex.re hi
      norm_num [extremalWeights] at hr
      have hnR : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hn
      have he : (n : ℝ) = 2 * (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
      exact hnm (by exact_mod_cast he)
  · have PN : compact_sl2.HasPrimitiveVectorWith v ((2 * k : ℕ) : ℂ) := by simpa using P
    rw [highest_string_zero_of_gt (2 * k) v PN n (Nat.lt_of_not_ge hn), map_zero]

/-- Reflection identifies the two extremal source evaluations. A joint
fibre map which vanishes on the highest vector therefore vanishes identically. -/
theorem jointSourceMap_zero_of_positive_zero (φ : U →ₗ[ℂ] D)
    (hφ : IsPlaneCartanEvaluation φ) (RU : U ≃ₗ[ℂ] U) (RD : D ≃ₗ[ℂ] D)
    (hRU : ∀ u, RU ⁅cartanH, u⁆ = -⁅cartanH, RU u⁆)
    (hRφ : IsPlaneReflectionEvaluation RU RD φ)
    (k : ℕ) (v : U) (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ)))
    (vp vm : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-(k : ℂ)))
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-(k : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤)
    (hpos : φ v = 0) : φ = 0 := by
  have hRu : RU v ≠ 0 := by
    intro he
    exact P.ne_zero (RU.injective (he.trans RU.map_zero.symm))
  have hHR : ⁅cartanH, RU v⁆ = -(2 * (k : ℂ)) • RU v := by
    have he := hRU v
    rw [P.lie_h, map_smul] at he
    apply neg_injective
    simpa only [neg_smul, neg_neg] using he.symm
  have hspan := Sl2Spectrum.highest_string_span compact_sl2 compact_sl2_spans (2 * (k : ℂ)) v P
  have hcycle := Sl2Spectrum.highest_string_lieSpan compact_sl2 compact_sl2_spans (2 * (k : ℂ)) v P
  have hmem : RU v ∈ LieSubmodule.lieSpan ℂ compactLie {v} := by
    change RU v ∈ (LieSubmodule.lieSpan ℂ compactLie {v}).toSubmodule
    rw [← hcycle, hspan]
    trivial
  have hline := eigenline_in_lieSpan (2 * (k : ℂ)) v P (2 * k) (RU v) hmem
    (by convert hHR using 1 <;> push_cast <;> congr 1 <;> ring)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hline
  have ha0 : a ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at ha
    exact hRu ha.symm
  have hRzero : φ (RU v) = 0 := by rw [hRφ, hpos, map_zero]
  have hnegative : φ (((LieModule.toEnd ℂ compactLie U loweringF) ^ (2 * k)) v) = 0 := by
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
    by_cases hn0 : n = 0
    · subst n; simpa using hpos
    · by_cases hnm : n = 2 * k
      · subst n; exact hnegative
      · exact sourceMap_zero_off_overlap φ hφ k v P vp vm Pp Pm hgen n hn0 hnm
  | zero => exact map_zero _
  | add x y hx hy ihx ihy => simp only [map_add, ihx, ihy, add_zero]
  | smul c x hx ih => simp only [map_smul, ih, smul_zero]

/-- A normalized joint source fibre map spans the entire space of joint fibre maps. -/
theorem jointSourceMap_scalar (RU : U ≃ₗ[ℂ] U) (RD : D ≃ₗ[ℂ] D)
    (hRU : ∀ u, RU ⁅cartanH, u⁆ = -⁅cartanH, RU u⁆)
    (k : ℕ) (hk : 0 < k) (v : U) (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ)))
    (vp vm : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-(k : ℂ)))
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-(k : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤)
    (ψ : U →ₗ[ℂ] D) (hψ : ψ ∈ planeJointIntertwiners RU RD) (hψv : ψ v = vp)
    (f : U →ₗ[ℂ] D) (hf : f ∈ planeJointIntertwiners RU RD) : ∃ c : ℂ, f = c • ψ := by
  have hfp := plane_fiber_positive_eigenline (k : ℝ) (by exact_mod_cast hk) vp vm Pp Pm hgen
    (f v) (by simpa using planeEvaluation_lowering_eigenvector f hf.1 (k : ℂ) v P 0)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hfp
  have hpos : (f - a • ψ) v = 0 := by
    change f v - a • ψ v = 0
    rw [hψv, ← ha, sub_self]
  have hg : f - a • ψ ∈ planeJointIntertwiners RU RD :=
    (planeJointIntertwiners RU RD).sub_mem hf ((planeJointIntertwiners RU RD).smul_mem a hψ)
  have hz := jointSourceMap_zero_of_positive_zero (f - a • ψ) hg.1 RU RD hRU hg.2
    k v P vp vm Pp Pm hgen hpos
  exact ⟨a, sub_eq_zero.mp hz⟩

end ClassicalFPP.SectionFour.RealPlane
