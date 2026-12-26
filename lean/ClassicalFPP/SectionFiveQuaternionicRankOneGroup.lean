import ClassicalFPP.SectionFiveQuaternionicTransition

/-! The quaternionic group preserving a form of signature `(d,1)`. -/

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

def endQuaternionIndefiniteRight (q : ℍ) (v : V) : V :=
  (endQuaternionScalarRight q v.1, v.2 * q)

def endQuaternionIndefiniteNorm (v : V) : ℝ := ‖v.1‖ ^ 2 - Quaternion.normSq v.2

variable (d) in
def endQuaternionRankOneGroup : Subgroup (V ≃ₗ[ℝ] V) where
  carrier := {A | (∀ q v, A (endQuaternionIndefiniteRight q v) =
    endQuaternionIndefiniteRight q (A v)) ∧ ∀ v, endQuaternionIndefiniteNorm (A v) =
      endQuaternionIndefiniteNorm v}
  one_mem' := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  mul_mem' := by
    rintro A B ⟨hA, qA⟩ ⟨hB, qB⟩
    constructor
    · intro q v
      change A (B (endQuaternionIndefiniteRight q v)) = _
      rw [hB, hA]
      rfl
    · intro v
      exact (qA (B v)).trans (qB v)
  inv_mem' := by
    rintro A ⟨hA, qA⟩
    constructor
    · intro q v
      apply A.injective
      change A (A.symm (endQuaternionIndefiniteRight q v)) =
        A (endQuaternionIndefiniteRight q (A.symm v))
      simpa using (hA q (A.symm v)).symm
    · intro v
      simpa using (qA (A.symm v)).symm

def endQuaternionCompactEmbedding :
    (endQuaternionUnitaryGroup d × unitary ℍ) →* endQuaternionRankOneGroup d where
  toFun g := ⟨g.1.val.toLinearEquiv.prodCongr (Unitary.mulLeft ℝ ℍ g.2).toLinearEquiv, by
    constructor
    · intro q v
      apply Prod.ext
      · exact g.1.property q v.1
      · change (g.2 : ℍ) * (v.2 * q) = ((g.2 : ℍ) * v.2) * q
        rw [mul_assoc]
    · intro v
      change ‖g.1.val v.1‖ ^ 2 - Quaternion.normSq ((Unitary.mulLeft ℝ ℍ g.2) v.2) = _
      simp [endQuaternionIndefiniteNorm, Quaternion.normSq_eq_norm_mul_self]⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    apply Prod.ext
    · rfl
    · exact one_mul v.2
  map_mul' g h := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    apply Prod.ext
    · rfl
    · exact mul_assoc _ _ _

@[simp] theorem endQuaternionCompactEmbedding_apply (A : endQuaternionUnitaryGroup d)
    (u : unitary ℍ) (v : V) :
    (endQuaternionCompactEmbedding (A, u)).val v = (A.val v.1, (u : ℍ) * v.2) := rfl

def endQuaternionDenominator (g : endQuaternionRankOneGroup d) (ζ : S) : ℍ :=
  (g.val ((ζ : E), 1)).2

theorem endQuaternionDenominator_ne_zero (g : endQuaternionRankOneGroup d) (ζ : S) :
    endQuaternionDenominator g ζ ≠ 0 := by
  intro h
  have hζ : ‖(ζ : E)‖ = 1 := by simp
  have hn : endQuaternionIndefiniteNorm (g.val ((ζ : E), 1)) = 0 := by
    rw [g.property.2]
    simp [endQuaternionIndefiniteNorm, hζ]
  change (g.val ((ζ : E), 1)).2 = 0 at h
  have hf : (g.val ((ζ : E), 1)).1 = 0 := by
    simp only [endQuaternionIndefiniteNorm, h, map_zero, sub_zero] at hn
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  have hg : g.val ((ζ : E), 1) = g.val 0 := by
    rw [map_zero]
    exact Prod.ext hf h
  exact one_ne_zero (congrArg Prod.snd (g.val.injective hg))

end ClassicalFPP.SectionFive
