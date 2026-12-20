import ClassicalFPP.SectionFourPlaneFiberEvaluation
import ClassicalFPP.SectionFourPlaneTransition

/-! Vanishing of the actual derived plane contribution and the full inducing evaluation. -/

noncomputable section
open LieModule Module
open scoped TensorProduct

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

section OuterWeights

variable {D : Type*} [AddCommGroup D] [Module ℂ D]

theorem outer_eigenvector_eq_zero (H : Module.End ℂ D) (a : ℝ) (vp vm : D)
    (hp : H vp = (a : ℂ) • vp) (hm : H vm = -(a : ℂ) • vm)
    (ξ : ℂ) (hlo : -a < ξ.re) (hhi : ξ.re < a) (w : D)
    (hw : w ∈ Submodule.span ℂ ({vp, vm} : Set D)) (hHw : H w = ξ • w) : w = 0 := by
  let A : Set ℂ := {(a : ℂ), -(a : ℂ)}
  let R := ⨆ z ∈ A, H.eigenspace z
  have hξ : ξ ∉ A := by
    intro he
    simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with he | he
    all_goals
      have hr := congrArg Complex.re he
      norm_num at hr
      linarith
  have hle : Submodule.span ℂ ({vp, vm} : Set D) ≤ R := by
    apply Submodule.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz
    · rw [hz]
      apply Submodule.mem_iSup_of_mem (a : ℂ)
      apply Submodule.mem_iSup_of_mem (show (a : ℂ) ∈ A by simp [A])
      exact Module.End.mem_eigenspace_iff.mpr hp
    · rw [hz]
      apply Submodule.mem_iSup_of_mem (-(a : ℂ))
      apply Submodule.mem_iSup_of_mem (show -(a : ℂ) ∈ A by simp [A])
      exact Module.End.mem_eigenspace_iff.mpr hm
  have hd : Disjoint (H.eigenspace ξ) R := H.eigenspaces_iSupIndep.disjoint_biSup hξ
  exact Submodule.disjoint_def.mp hd w (Module.End.mem_eigenspace_iff.mpr hHw) (hle hw)

end OuterWeights

variable {W D : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule compactLie W] [LieModule ℂ compactLie W]
  [AddCommGroup D] [Module ℂ D] [LieRingModule planeLie D] [LieModule ℂ planeLie D]

theorem activeCoordinate_cartan (Y : symmetricTracefree) : activeCoordinate ⁅cartanH, Y⁆ = 0 := by
  have ha : activeCoordinate ⁅compactRotation 0 1, Y⁆ = 0 := by
    change rotationAdjoint 0 1 Y.val 2 2 = 0
    exact (rotationAdjoint_active Y.val).1
  rw [cartanH, smul_lie, map_smul, ha, smul_zero]

theorem detectionEvaluation_cartan (φ : W →ₗ[ℂ] D) (hφ : IsPlaneCartanEvaluation φ) :
    IsPlaneCartanEvaluation (W := symmetricTracefree ⊗[ℂ] W) (D := D) (detectionEvaluation φ) := by
  intro t
  induction t using TensorProduct.induction_on with
  | zero =>
    change detectionEvaluation φ
      (LieModule.toEnd ℂ compactLie (symmetricTracefree ⊗[ℂ] W) cartanH 0) =
        (2 : ℂ) • LieModule.toEnd ℂ planeLie D planeH (detectionEvaluation φ 0)
    rw [map_zero, map_zero, map_zero, smul_zero]
  | tmul Y w =>
    simp only [TensorProduct.LieModule.lie_tmul_right, map_add, detectionEvaluation_tmul,
      activeCoordinate_cartan, zero_smul, zero_add, hφ w, lie_smul, smul_smul]
    module
  | add t s ht hs =>
    rw [lie_add cartanH t s, map_add, ht, hs, map_add, lie_add, smul_add]

def derivedPlaneEvaluation (φ : W →ₗ[ℂ] D) : symmetricTracefree ⊗[ℂ] W →ₗ[ℂ] D :=
  TensorProduct.lift
    { toFun Y := (LieModule.toEnd ℂ planeLie D (planeSymmetricPart Y)).comp φ
      map_add' Y Z := by apply LinearMap.ext; intro w; simp
      map_smul' c Y := by apply LinearMap.ext; intro w; simp }

@[simp] theorem derivedPlaneEvaluation_tmul (φ : W →ₗ[ℂ] D)
    (Y : symmetricTracefree) (w : W) :
    derivedPlaneEvaluation φ (Y ⊗ₜ[ℂ] w) = ⁅planeSymmetricPart Y, φ w⁆ := rfl

theorem derivedPlaneEvaluation_cartan (φ : W →ₗ[ℂ] D) (hφ : IsPlaneCartanEvaluation φ) :
    IsPlaneCartanEvaluation (W := symmetricTracefree ⊗[ℂ] W) (D := D) (derivedPlaneEvaluation φ) := by
  intro t
  induction t using TensorProduct.induction_on with
  | zero =>
    change derivedPlaneEvaluation φ
      (LieModule.toEnd ℂ compactLie (symmetricTracefree ⊗[ℂ] W) cartanH 0) =
        (2 : ℂ) • LieModule.toEnd ℂ planeLie D planeH (derivedPlaneEvaluation φ 0)
    rw [map_zero, map_zero, map_zero, smul_zero]
  | tmul Y w =>
    simp only [TensorProduct.LieModule.lie_tmul_right, map_add, derivedPlaneEvaluation_tmul,
      planeSymmetricPart_cartan, smul_lie, hφ w, lie_smul]
    rw [leibniz_lie planeH (planeSymmetricPart Y) (φ w), smul_add]
  | add t s ht hs =>
    rw [lie_add cartanH t s, map_add, ht, hs, map_add, lie_add, smul_add]

theorem plane_positive_root_weight (k : ℝ) (vp : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-(k : ℂ))) :
    ⁅planeH, ⁅planeE, vp⁆⁆ = ((k : ℂ) + 2) • ⁅planeE, vp⁆ := by
  have hh : ⁅planeH, vp⁆ = (k : ℂ) • vp := by
    have he := Pp.lie_h
    rw [neg_lie, neg_smul] at he
    exact neg_injective he
  rw [leibniz_lie, plane_sl2.lie_h_e_smul ℂ, smul_lie, hh, lie_smul]
  module

theorem plane_negative_root_weight (k : ℝ) (vm : D)
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-(k : ℂ))) :
    ⁅planeH, ⁅planeF, vm⁆⁆ = -((k : ℂ) + 2) • ⁅planeF, vm⁆ := by
  convert Pm.lie_h_pow_toEnd_f 1 using 1 <;> simp <;> congr 1 <;> ring

/-- The range consists of the two raised extremal fibre lines; the
annihilation of the opposite roots is part of the original primitive data. -/
theorem derivedPlaneEvaluation_range (φ : W →ₗ[ℂ] D) (k : ℝ) (vp vm : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-(k : ℂ)))
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-(k : ℂ)))
    (hφ : ∀ w, φ w ∈ Submodule.span ℂ ({vp, vm} : Set D))
    (t : symmetricTracefree ⊗[ℂ] W) :
    derivedPlaneEvaluation φ t ∈ Submodule.span ℂ ({⁅planeE, vp⁆, ⁅planeF, vm⁆} : Set D) := by
  let R := Submodule.span ℂ ({⁅planeE, vp⁆, ⁅planeF, vm⁆} : Set D)
  have hY (Y : symmetricTracefree) (z : D) (hz : z ∈ Submodule.span ℂ ({vp, vm} : Set D)) :
      ⁅planeSymmetricPart Y, z⁆ ∈ R := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hz | hz
      · rw [hz, planeSymmetricPart_eq_roots, add_lie, smul_lie, smul_lie,
          Pp.lie_e, smul_zero, add_zero]
        exact R.smul_mem _ (Submodule.subset_span (by simp))
      · rw [hz, planeSymmetricPart_eq_roots, add_lie, smul_lie, smul_lie,
          Pm.lie_e, smul_zero, zero_add]
        exact R.smul_mem _ (Submodule.subset_span (by simp))
    | zero => simpa only [lie_zero] using R.zero_mem
    | add x y hx hy ihx ihy => rw [lie_add]; exact R.add_mem ihx ihy
    | smul c x hx ih => rw [lie_smul]; exact R.smul_mem c ih
  induction t using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using R.zero_mem
  | tmul Y w => exact hY Y (φ w) (hφ w)
  | add t s ht hs => rw [map_add]; exact R.add_mem ht hs

variable [Module.Finite ℂ W] [LieModule.IsIrreducible ℂ compactLie W]

/-- The derived plane contribution vanishes on the actual highest-weight
target, using only the two original extremal generators of the fibre. -/
theorem derivedPlaneEvaluation_vanishes_on_target (φ : W →ₗ[ℂ] D)
    (hφ : IsPlaneCartanEvaluation φ) (k : ℕ) (hk : 0 < k) (v : W)
    (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ))) (hv : φ v ≠ 0)
    (vp vm : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-((k : ℝ) : ℂ)))
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-((k : ℝ) : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤)
    (t : symmetricTracefree ⊗[ℂ] W) (ht : t ∈ targetSubmodule (k : ℂ) v) :
    derivedPlaneEvaluation φ t = 0 := by
  have hφrange := planeEvaluation_range_extremal φ hφ k hk v P vp vm Pp Pm hgen
  have hDrange := derivedPlaneEvaluation_range φ (k : ℝ) vp vm Pp Pm hφrange
  have hDcartan := derivedPlaneEvaluation_cartan φ hφ
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hk)
  have Q := targetHighest_primitive φ hk0 v P hv
  have QN : compact_sl2.HasPrimitiveVectorWith (targetHighest (k : ℂ) v)
      ((2 * (k + 1) : ℕ) : ℂ) := by simpa using Q
  have hspan := Sl2Spectrum.highest_string_lieSpan compact_sl2 compact_sl2_spans
    ((2 * (k + 1) : ℕ) : ℂ) (targetHighest (k : ℂ) v) QN
  change t ∈ (LieSubmodule.lieSpan ℂ compactLie {targetHighest (k : ℂ) v}).toSubmodule at ht
  rw [← hspan] at ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨n, rfl⟩ := ht
    change derivedPlaneEvaluation φ
      (((LieModule.toEnd ℂ compactLie (symmetricTracefree ⊗[ℂ] W) loweringF) ^ n)
        (targetHighest (k : ℂ) v)) = 0
    by_cases hn : n ≤ 2 * (k + 1)
    · refine outer_eigenvector_eq_zero (LieModule.toEnd ℂ planeLie D planeH) ((k : ℝ) + 2)
        ⁅planeE, vp⁆ ⁅planeF, vm⁆ (by simpa using plane_positive_root_weight (k : ℝ) vp Pp)
        (by simpa using plane_negative_root_weight (k : ℝ) vm Pm)
        ((k : ℂ) + 1 - (n : ℂ)) ?_ ?_ _ (hDrange _)
        (planeEvaluation_lowering_eigenvector (W := symmetricTracefree ⊗[ℂ] W) (D := D)
          (derivedPlaneEvaluation φ) hDcartan
          ((k : ℂ) + 1) (targetHighest (k : ℂ) v) Q n)
      · have hnR : (n : ℝ) ≤ 2 * ((k : ℝ) + 1) := by exact_mod_cast hn
        norm_num
        linarith
      · norm_num
        linarith [Nat.cast_nonneg (α := ℝ) n]
    · rw [highest_string_zero_of_gt (2 * (k + 1)) (targetHighest (k : ℂ) v) QN n
        (Nat.lt_of_not_ge hn), map_zero]
  | zero => exact map_zero _
  | add x y hx hy ihx ihy => simp only [map_add, ihx, ihy, add_zero]
  | smul c x hx ih => simp only [map_smul, ih, smul_zero]

def fullPlaneInducingEvaluation (φ : W →ₗ[ℂ] D) (x t : ℂ) :
    symmetricTracefree ⊗[ℂ] W →ₗ[ℂ] D :=
  derivedPlaneEvaluation φ + normalizedPlaneEvaluation φ (x - t)

omit [Module.Finite ℂ W] [LieModule.IsIrreducible ℂ compactLie W] in
/-- This is the evaluation of the actual normalized inflated action,
including the derived plane term and the compact differential. -/
theorem fullPlaneInducingEvaluation_tmul (φ : W →ₗ[ℂ] D) (x t : ℂ)
    (Y : symmetricTracefree) (w : W) :
    fullPlaneInducingEvaluation φ x t (Y ⊗ₜ[ℂ] w) =
      normalizedPlaneInducingAction (planeUntwistedAction (D := D)) x t (planeParabolicPart Y) (φ w) -
        φ ⁅compactTangent Y, w⁆ := by
  rw [normalizedPlaneInducingAction_part, planeUntwistedAction_part]
  simp only [fullPlaneInducingEvaluation, LinearMap.add_apply, derivedPlaneEvaluation_tmul,
    normalizedPlaneEvaluation_tmul]
  abel

theorem fullPlaneInducingEvaluation_on_target (φ : W →ₗ[ℂ] D)
    (hφ : IsPlaneCartanEvaluation φ) (k : ℕ) (hk : 0 < k) (v : W)
    (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ))) (hv : φ v ≠ 0)
    (vp vm : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-((k : ℝ) : ℂ)))
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-((k : ℝ) : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤) (x t : ℂ) :
    (fullPlaneInducingEvaluation φ x t).comp (targetSubmodule (k : ℂ) v).incl.toLinearMap =
      (x - t + ((k : ℂ) + 1) / 2) •
        (detectionEvaluation φ).comp (targetSubmodule (k : ℂ) v).incl.toLinearMap := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hk)
  have he := normalizedPlaneEvaluation_on_target φ hk0 v P hv (x - t)
  apply LinearMap.ext
  intro w
  have hew := LinearMap.congr_fun he w
  change fullPlaneInducingEvaluation φ x t w.val = _
  rw [fullPlaneInducingEvaluation, LinearMap.add_apply,
    derivedPlaneEvaluation_vanishes_on_target φ hφ k hk v P hv vp vm Pp Pm hgen w.val w.property,
    zero_add]
  exact hew

end ClassicalFPP.SectionFour.RealPlane
