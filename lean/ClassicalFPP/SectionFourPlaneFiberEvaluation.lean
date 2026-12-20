import ClassicalFPP.SectionFourPlaneFiberSpectrum
import ClassicalFPP.SectionFourPlaneLevi
import ClassicalFPP.SectionFourPlaneWeights

/-! The inducing-fibre evaluation has image in the two original extremal lines. -/

noncomputable section
open LieModule Module

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

variable {W D : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule compactLie W] [LieModule ℂ compactLie W]
  [AddCommGroup D] [Module ℂ D] [LieRingModule planeLie D] [LieModule ℂ planeLie D]

/-- The compact Cartan condition, in the two normalizations used by
the orthogonal type and the inducing plane. -/
def IsPlaneCartanEvaluation (φ : W →ₗ[ℂ] D) : Prop :=
  ∀ w : W, φ ⁅cartanH, w⁆ = (2 : ℂ) • ⁅planeH, φ w⁆

theorem planeEvaluation_lowering_eigenvector (φ : W →ₗ[ℂ] D)
    (hφ : IsPlaneCartanEvaluation φ) (k : ℂ) (v : W)
    (P : compact_sl2.HasPrimitiveVectorWith v (2 * k)) (n : ℕ) :
    ⁅planeH, φ (((LieModule.toEnd ℂ compactLie W loweringF) ^ n) v)⁆ =
      (k - (n : ℂ)) • φ (((LieModule.toEnd ℂ compactLie W loweringF) ^ n) v) := by
  apply smul_right_injective D (show (2 : ℂ) ≠ 0 by norm_num)
  calc
    (2 : ℂ) • ⁅planeH, φ (((LieModule.toEnd ℂ compactLie W loweringF) ^ n) v)⁆ =
        φ ⁅cartanH, ((LieModule.toEnd ℂ compactLie W loweringF) ^ n) v⁆ := (hφ _).symm
    _ = (2 * k - 2 * (n : ℂ)) • φ (((LieModule.toEnd ℂ compactLie W loweringF) ^ n) v) := by
      rw [P.lie_h_pow_toEnd_f, map_smul]
    _ = (2 : ℂ) • ((k - (n : ℂ)) • φ (((LieModule.toEnd ℂ compactLie W loweringF) ^ n) v)) := by
      module

variable [Module.Finite ℂ W] [LieModule.IsIrreducible ℂ compactLie W]

/-- No other inducing-fibre weight can be reached from the original
finite compact type. -/
theorem planeEvaluation_range_extremal (φ : W →ₗ[ℂ] D)
    (hφ : IsPlaneCartanEvaluation φ) (k : ℕ) (hk : 0 < k) (v : W)
    (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ))) (vp vm : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-((k : ℝ) : ℂ)))
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-((k : ℝ) : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤) (w : W) :
    φ w ∈ Submodule.span ℂ ({vp, vm} : Set D) := by
  let R := Submodule.span ℂ ({vp, vm} : Set D)
  have hspan := Sl2Spectrum.highest_string_span compact_sl2 compact_sl2_spans (2 * (k : ℂ)) v P
  have hw : w ∈ Submodule.span ℂ (Set.range (fun n : ℕ ↦
      ((LieModule.toEnd ℂ compactLie W loweringF) ^ n) v)) := by rw [hspan]; trivial
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨n, rfl⟩ := hw
    change φ (((LieModule.toEnd ℂ compactLie W loweringF) ^ n) v) ∈ R
    by_cases hn : n ≤ 2 * k
    · refine middle_eigenvector_in_extremal_span plane_sl2 plane_sl2_spans (k : ℝ)
        (by exact_mod_cast hk) vp vm Pp Pm hgen ((k : ℂ) - (n : ℂ)) ?_ ?_ _
        (planeEvaluation_lowering_eigenvector φ hφ (k : ℂ) v P n)
      · have hnR : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hn
        norm_num
        linarith
      · norm_num
    · have PN : compact_sl2.HasPrimitiveVectorWith v ((2 * k : ℕ) : ℂ) := by simpa using P
      rw [highest_string_zero_of_gt (2 * k) v PN n (Nat.lt_of_not_ge hn), map_zero]
      exact R.zero_mem
  | zero => simpa only [map_zero] using R.zero_mem
  | add x y hx hy ihx ihy => rw [map_add]; exact R.add_mem ihx ihy
  | smul c x hx ih => rw [map_smul]; exact R.smul_mem c ih

end ClassicalFPP.SectionFour.RealPlane
