import ClassicalFPP.SectionFiveQuaternionicIndefiniteHermitian

/-! The fractional action on the quaternionic boundary sphere. -/

noncomputable section
open MeasureTheory Metric
open scoped Quaternion

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d × Fin 4)
local notation "V" => E × ℍ
local notation "S" => sphere (0 : E) 1
local notation "G" => endQuaternionRankOneGroup d

theorem endQuaternionIndefiniteRight_one (v : V) : endQuaternionIndefiniteRight 1 v = v := by
  apply Prod.ext
  · apply endQuaternionTuple.injective
    apply PiLp.ext
    intro i
    simp [endQuaternionIndefiniteRight]
  · simp [endQuaternionIndefiniteRight]

theorem endQuaternionIndefiniteRight_mul (p q : ℍ) (v : V) :
    endQuaternionIndefiniteRight q (endQuaternionIndefiniteRight p v) =
      endQuaternionIndefiniteRight (p * q) v := by
  apply Prod.ext
  · apply endQuaternionTuple.injective
    apply PiLp.ext
    intro i
    simp [endQuaternionIndefiniteRight, mul_assoc]
  · simp [endQuaternionIndefiniteRight, mul_assoc]

def endQuaternionBoundaryValue (g : G) (ζ : S) : E :=
  endQuaternionScalarRight (endQuaternionDenominator g ζ)⁻¹ (g.val ((ζ : E), 1)).1

theorem endQuaternionBoundaryValue_norm (g : G) (ζ : S) :
    ‖endQuaternionBoundaryValue g ζ‖ = 1 := by
  have hn : ‖(g.val ((ζ : E), 1)).1‖ ^ 2 = Quaternion.normSq (endQuaternionDenominator g ζ) := by
    have h := g.property.2 ((ζ : E), 1)
    have hζ : ‖(ζ : E)‖ = 1 := by simp
    simpa [endQuaternionIndefiniteNorm, endQuaternionDenominator, hζ, sub_eq_zero] using h
  have hs : ‖endQuaternionBoundaryValue g ζ‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [endQuaternionBoundaryValue, endQuaternionScalarRight_norm_sq, Quaternion.normSq_inv, hn,
      mul_inv_cancel₀ (Quaternion.normSq_ne_zero.mpr (endQuaternionDenominator_ne_zero g ζ))]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hs

def endQuaternionBoundary (g : G) (ζ : S) : S :=
  ⟨endQuaternionBoundaryValue g ζ, by simpa using endQuaternionBoundaryValue_norm g ζ⟩

theorem endQuaternionBoundary_factor (g : G) (ζ : S) :
    g.val ((ζ : E), 1) = endQuaternionIndefiniteRight (endQuaternionDenominator g ζ)
      ((endQuaternionBoundary g ζ : E), 1) := by
  apply Prod.ext
  · apply endQuaternionTuple.injective
    apply PiLp.ext
    intro i
    change endQuaternion (g.val ((ζ : E), 1)).1 i =
      endQuaternion (endQuaternionScalarRight (endQuaternionDenominator g ζ)
        (endQuaternionBoundaryValue g ζ)) i
    simp [endQuaternionBoundaryValue, mul_assoc, endQuaternionDenominator_ne_zero]
  · simp [endQuaternionIndefiniteRight, endQuaternionDenominator]

theorem endQuaternionDenominator_mul (g h : G) (ζ : S) :
    endQuaternionDenominator (g * h) ζ =
      endQuaternionDenominator g (endQuaternionBoundary h ζ) * endQuaternionDenominator h ζ := by
  change (g.val (h.val ((ζ : E), 1))).2 = _
  rw [endQuaternionBoundary_factor h ζ, g.property.1]
  rfl

@[simp] theorem endQuaternionDenominator_one (ζ : S) : endQuaternionDenominator 1 ζ = 1 := rfl

@[simp] theorem endQuaternionBoundary_one (ζ : S) : endQuaternionBoundary 1 ζ = ζ := by
  have h := endQuaternionBoundary_factor (1 : G) ζ
  rw [endQuaternionDenominator_one, endQuaternionIndefiniteRight_one] at h
  exact Subtype.ext (congrArg Prod.fst h).symm

theorem endQuaternionBoundary_mul (g h : G) (ζ : S) :
    endQuaternionBoundary (g * h) ζ = endQuaternionBoundary g (endQuaternionBoundary h ζ) := by
  have hf : (g * h).val ((ζ : E), 1) =
      endQuaternionIndefiniteRight (endQuaternionDenominator (g * h) ζ)
        ((endQuaternionBoundary g (endQuaternionBoundary h ζ) : E), 1) := by
    change g.val (h.val ((ζ : E), 1)) = _
    rw [endQuaternionBoundary_factor h ζ, g.property.1,
      endQuaternionBoundary_factor g (endQuaternionBoundary h ζ),
      endQuaternionIndefiniteRight_mul, endQuaternionDenominator_mul]
  rw [endQuaternionBoundary_factor (g * h) ζ] at hf
  apply Subtype.ext
  apply endQuaternionTuple.injective
  apply PiLp.ext
  intro i
  have hi := congrArg (fun v : V ↦ endQuaternion v.1 i) hf
  simp only [endQuaternionIndefiniteRight, endQuaternionScalarRight_apply] at hi
  exact mul_right_cancel₀ (endQuaternionDenominator_ne_zero (g * h) ζ) hi

def endQuaternionBoundaryEquiv (g : G) : S ≃ S where
  toFun := endQuaternionBoundary g
  invFun := endQuaternionBoundary g⁻¹
  left_inv ζ := by rw [← endQuaternionBoundary_mul, inv_mul_cancel, endQuaternionBoundary_one]
  right_inv ζ := by rw [← endQuaternionBoundary_mul, mul_inv_cancel, endQuaternionBoundary_one]

theorem endQuaternionDenominator_continuous (g : G) : Continuous (endQuaternionDenominator g) :=
  continuous_snd.comp (g.val.toContinuousLinearEquiv.continuous.comp
    (continuous_subtype_val.prodMk continuous_const))

theorem endQuaternionBoundary_continuous (g : G) : Continuous (endQuaternionBoundary g) := by
  apply Continuous.subtype_mk
  change Continuous (fun ζ : S ↦ endQuaternionTuple.symm (WithLp.toLp 2
    (fun i ↦ endQuaternion (g.val ((ζ : E), 1)).1 i * (endQuaternionDenominator g ζ)⁻¹)))
  apply endQuaternionTuple.symm.continuous.comp
  apply (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℍ)).comp
  apply continuous_pi
  intro i
  have hg := g.val.toContinuousLinearEquiv.continuous.comp
    (continuous_subtype_val.prodMk continuous_const : Continuous (fun ζ : S ↦ ((ζ : E), (1 : ℍ))))
  exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℍ) i).comp
    (endQuaternionTuple.continuous.comp (continuous_fst.comp hg))).mul
      ((endQuaternionDenominator_continuous g).inv₀ (endQuaternionDenominator_ne_zero g))

def endQuaternionBoundaryHomeomorph (g : G) : S ≃ₜ S where
  toEquiv := endQuaternionBoundaryEquiv g
  continuous_toFun := endQuaternionBoundary_continuous g
  continuous_invFun := endQuaternionBoundary_continuous g⁻¹

@[simp] theorem endQuaternionDenominator_compact (A : endQuaternionUnitaryGroup d)
    (u : unitary ℍ) (ζ : S) :
    endQuaternionDenominator (endQuaternionCompactEmbedding (A, u)) ζ = (u : ℍ) := by
  change (u : ℍ) * 1 = (u : ℍ)
  exact mul_one _

end ClassicalFPP.SectionFive
