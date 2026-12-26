import ClassicalFPP.SectionFiveQuaternionicInducedCompact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Hyperbolic transformations in the quaternionic rank-one group. -/

noncomputable section
open scoped Quaternion InnerProductSpace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

def endQuaternionHyperbolicLinear (a b : ℝ) : (ℍ × ℍ) →ₗ[ℝ] (ℍ × ℍ) :=
  (a • LinearMap.fst ℝ ℍ ℍ + b • LinearMap.snd ℝ ℍ ℍ).prod
    (b • LinearMap.fst ℝ ℍ ℍ + a • LinearMap.snd ℝ ℍ ℍ)

def endQuaternionHyperbolicEquiv (a b : ℝ) (h : a ^ 2 - b ^ 2 = 1) :
    (ℍ × ℍ) ≃ₗ[ℝ] (ℍ × ℍ) where
  toLinearMap := endQuaternionHyperbolicLinear a b
  invFun := endQuaternionHyperbolicLinear a (-b)
  left_inv v := by
    apply Prod.ext
    · change a • (a • v.1 + b • v.2) + (-b) • (b • v.1 + a • v.2) = v.1
      calc
        _ = (a ^ 2 - b ^ 2) • v.1 := by module
        _ = v.1 := by rw [h, one_smul]
    · change (-b) • (a • v.1 + b • v.2) + a • (b • v.1 + a • v.2) = v.2
      calc
        _ = (a ^ 2 - b ^ 2) • v.2 := by module
        _ = v.2 := by rw [h, one_smul]
  right_inv v := by
    apply Prod.ext
    · change a • (a • v.1 + (-b) • v.2) + b • ((-b) • v.1 + a • v.2) = v.1
      calc
        _ = (a ^ 2 - b ^ 2) • v.1 := by module
        _ = v.1 := by rw [h, one_smul]
    · change b • (a • v.1 + (-b) • v.2) + a • ((-b) • v.1 + a • v.2) = v.2
      calc
        _ = (a ^ 2 - b ^ 2) • v.2 := by module
        _ = v.2 := by rw [h, one_smul]

theorem endQuaternionHyperbolic_norm (a b : ℝ) (q w : ℍ) :
    Quaternion.normSq (a • q + b • w) - Quaternion.normSq (b • q + a • w) =
      (a ^ 2 - b ^ 2) * (Quaternion.normSq q - Quaternion.normSq w) := by
  simp [Quaternion.normSq_add, Quaternion.normSq_smul, star_smul,
    smul_smul]
  ring

theorem endQuaternion_norm_sq_sum {d : ℕ} (z : EuclideanSpace ℝ (Fin d × Fin 4)) :
    ‖z‖ ^ 2 = ∑ i, Quaternion.normSq (endQuaternion z i) := by
  rw [← real_inner_self_eq_norm_sq,
    ← (endQuaternionTuple (d := d)).inner_map_map z z, PiLp.inner_apply]
  simp only [endQuaternionTuple_apply, Quaternion.inner_self]

variable (m : ℕ)
local notation "E" => EuclideanSpace ℝ (Fin (m + 1) × Fin 4)
local notation "V" => E × ℍ
local notation "T" => Fin m → ℍ

def endQuaternionBoostCoordinates : V ≃ₗ[ℝ] (ℍ × ℍ) × T :=
  (((endQuaternionTuple.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℍ))).trans
      (Fin.consLinearEquiv ℝ (fun _ : Fin (m + 1) ↦ ℍ)).symm).prodCongr (LinearEquiv.refl ℝ ℍ)).trans
    ((LinearEquiv.prodAssoc ℝ ℍ T ℍ).trans
      (((LinearEquiv.refl ℝ ℍ).prodCongr (LinearEquiv.prodComm ℝ T ℍ)).trans
        (LinearEquiv.prodAssoc ℝ ℍ ℍ T).symm))

@[simp] theorem endQuaternionBoostCoordinates_apply (v : V) :
    endQuaternionBoostCoordinates m v =
      ((endQuaternion v.1 0, v.2), fun i ↦ endQuaternion v.1 i.succ) := rfl

def endQuaternionBoostLinearEquiv (a b : ℝ) (h : a ^ 2 - b ^ 2 = 1) : V ≃ₗ[ℝ] V :=
  (endQuaternionBoostCoordinates m).trans
    (((endQuaternionHyperbolicEquiv a b h).prodCongr (LinearEquiv.refl ℝ T)).trans
      (endQuaternionBoostCoordinates m).symm)

theorem endQuaternionBoost_split (a b : ℝ) (h : a ^ 2 - b ^ 2 = 1) (v : V) :
    endQuaternionBoostCoordinates m (endQuaternionBoostLinearEquiv m a b h v) =
      ((a • endQuaternion v.1 0 + b • v.2, b • endQuaternion v.1 0 + a • v.2),
        fun i ↦ endQuaternion v.1 i.succ) := by
  change endQuaternionBoostCoordinates m ((endQuaternionBoostCoordinates m).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

@[simp] theorem endQuaternionBoost_first (a b : ℝ) (h : a ^ 2 - b ^ 2 = 1) (v : V) :
    endQuaternion (endQuaternionBoostLinearEquiv m a b h v).1 0 =
      a • endQuaternion v.1 0 + b • v.2 :=
  congrArg (fun t : (ℍ × ℍ) × T ↦ t.1.1) (endQuaternionBoost_split m a b h v)

@[simp] theorem endQuaternionBoost_last (a b : ℝ) (h : a ^ 2 - b ^ 2 = 1) (v : V) :
    (endQuaternionBoostLinearEquiv m a b h v).2 = b • endQuaternion v.1 0 + a • v.2 :=
  congrArg (fun t : (ℍ × ℍ) × T ↦ t.1.2) (endQuaternionBoost_split m a b h v)

@[simp] theorem endQuaternionBoost_tail (a b : ℝ) (h : a ^ 2 - b ^ 2 = 1) (v : V) (i : Fin m) :
    endQuaternion (endQuaternionBoostLinearEquiv m a b h v).1 i.succ = endQuaternion v.1 i.succ :=
  congrArg (fun t : (ℍ × ℍ) × T ↦ t.2 i) (endQuaternionBoost_split m a b h v)

theorem endQuaternionBoost_right (a b : ℝ) (h : a ^ 2 - b ^ 2 = 1) (q : ℍ) (v : V) :
    endQuaternionBoostLinearEquiv m a b h (endQuaternionIndefiniteRight q v) =
      endQuaternionIndefiniteRight q (endQuaternionBoostLinearEquiv m a b h v) := by
  apply (endQuaternionBoostCoordinates m).injective
  simp [endQuaternionBoostCoordinates_apply, endQuaternionIndefiniteRight,
    add_mul]

theorem endQuaternionBoost_norm (a b : ℝ) (h : a ^ 2 - b ^ 2 = 1) (v : V) :
    endQuaternionIndefiniteNorm (endQuaternionBoostLinearEquiv m a b h v) =
      endQuaternionIndefiniteNorm v := by
  have hp := endQuaternionHyperbolic_norm a b (endQuaternion v.1 0) v.2
  rw [h, one_mul] at hp
  simp only [endQuaternionIndefiniteNorm, endQuaternion_norm_sq_sum, Fin.sum_univ_succ,
    endQuaternionBoost_first, endQuaternionBoost_tail, endQuaternionBoost_last]
  linarith

def endQuaternionBoostElement (a b : ℝ) (h : a ^ 2 - b ^ 2 = 1) :
    endQuaternionRankOneGroup (m + 1) :=
  ⟨endQuaternionBoostLinearEquiv m a b h,
    endQuaternionBoost_right m a b h, endQuaternionBoost_norm m a b h⟩

def endQuaternionBoost (t : ℝ) : endQuaternionRankOneGroup (m + 1) :=
  endQuaternionBoostElement m (Real.cosh t) (Real.sinh t) (Real.cosh_sq_sub_sinh_sq t)

theorem endQuaternionDenominator_boost (t : ℝ)
    (ζ : Metric.sphere (0 : E) 1) :
    endQuaternionDenominator (endQuaternionBoost m t) ζ =
      Real.sinh t • endQuaternion (ζ : E) 0 + Real.cosh t • (1 : ℍ) :=
  endQuaternionBoost_last m _ _ _ ((ζ : E), 1)

@[simp] theorem endQuaternionBoost_zero : endQuaternionBoost m 0 = 1 := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  apply (endQuaternionBoostCoordinates m).injective
  change endQuaternionBoostCoordinates m
    (endQuaternionBoostLinearEquiv m (Real.cosh 0) (Real.sinh 0) _ v) =
      endQuaternionBoostCoordinates m v
  rw [endQuaternionBoost_split, endQuaternionBoostCoordinates_apply]
  simp

theorem endQuaternionBoost_add (s t : ℝ) :
    endQuaternionBoost m (s + t) = endQuaternionBoost m s * endQuaternionBoost m t := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  have h0 (r : ℝ) (w : V) : endQuaternion ((endQuaternionBoost m r).val w).1 0 =
      Real.cosh r • endQuaternion w.1 0 + Real.sinh r • w.2 := endQuaternionBoost_first m _ _ _ w
  have h1 (r : ℝ) (w : V) : ((endQuaternionBoost m r).val w).2 =
      Real.sinh r • endQuaternion w.1 0 + Real.cosh r • w.2 := endQuaternionBoost_last m _ _ _ w
  have ht (r : ℝ) (w : V) (i : Fin m) :
      endQuaternion ((endQuaternionBoost m r).val w).1 i.succ = endQuaternion w.1 i.succ :=
    endQuaternionBoost_tail m _ _ _ w i
  have hc : endQuaternionBoostCoordinates m ((endQuaternionBoost m (s + t)).val v) =
      endQuaternionBoostCoordinates m ((endQuaternionBoost m s).val ((endQuaternionBoost m t).val v)) := by
    simp only [endQuaternionBoostCoordinates_apply, h0, h1, ht, Real.cosh_add, Real.sinh_add]
    apply Prod.ext
    · apply Prod.ext <;> module
    · rfl
  apply (endQuaternionBoostCoordinates m).injective
  simpa only [Subgroup.coe_mul, LinearEquiv.mul_apply] using hc

theorem endQuaternionBoost_neg (t : ℝ) : endQuaternionBoost m (-t) = (endQuaternionBoost m t)⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [← endQuaternionBoost_add, neg_add_cancel, endQuaternionBoost_zero]

end ClassicalFPP.SectionFive
