import AlgebraicFPP.Symplectic.SplitRefinedProduct
import AlgebraicFPP.Symplectic.SplitLevelOrder

/-! Entry descriptions of the parabolic, Levi, and radical on the
retained pair of rows under the single-level refinement. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


namespace LevelRefinement

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hm : Monotone F) (ho : ∀ t, F (-t) = -F t) (a : ℝ) (ha : 0 < a)
local notation "c" => signedContent μ
local notation "s" => F ∘ signedContent μ
local notation "p" => (contentLevelIndexSet s a).card
local notation "q" => (contentLevelIndexSet s (-a)).card
local notation "m" => p + q
local notation "t" => refineLevel F a ∘ signedContent μ
local notation "e" => contentLocalProductAxes s a ha
local notation "ι" => fun i : Fin m ↦ (e).symm (.inl i)
local notation "u" => fun i : Fin m ↦ compactFactorSigns p q i * t ((ι) i)
local notation "η" => contentLocalTwistedWeight s a μ
local notation "t₀" => contentLevelDelta s a
local notation "r" => (contentLocalComplementSet s a).card
local notation "s₁" => s ∘ (e).symm ∘ Sum.inl
local notation "s₂" => s ∘ (e).symm ∘ Sum.inr
local notation "L" => originalRotationLeviLie m (s₁)
local notation "S" => originalRotationLeviLie r (s₂)
local notation "J" => contentLeviProductLieEquiv s (e) (contentLocalProductAxes_abs_disjoint s a ha)
local notation "E" => splitLevelProduct s a ha
local notation "M" => contentLocalNativeFactorLieEquiv s a ha

private theorem join_as_native (x : L) (y : S) : (J) (x,y) = (E) ((M) x,y) := by
  change (J) (x,y) = (J) ((M).symm ((M) x),y)
  rw [LieEquiv.symm_apply_apply]

include ho in
theorem joined_entries (U : Set ℂ) (x : L) (y : S) :
    ((J) (x,y)).val ∈ originalGradingPart n (t) U ↔
      (∀ i k, ((u) i : ℂ) - ((u) k : ℂ) ∉ U → (M) x i k = 0) ∧ (0 ∉ U → y = 0) := by
  rw [join_as_native]
  exact refined_entries (c) F ho a ha U ((M) x) y

variable {b : ℕ}

private theorem eq_of_order {α : Type} (v : α → ℝ) (w : α → Fin b)
    (h : ∀ i j, v i < v j ↔ w i < w j) (i j : α) : v i = v j ↔ w i = w j := by
  simp only [le_antisymm_iff,← not_lt,h]

include hμ hm ho in
theorem joined_parabolic (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (h : (η) = d.lowestWeight) (x : L) (y : S) :
    ((J) (x,y)).val ∈ originalGradedParabolic n (t) ↔
      ∀ i k, d.coordinateBlock i < d.coordinateBlock k → (M) x i k = 0 := by
  change ((J) (x,y)).val ∈ (originalGradedParabolic n (t)).toSubmodule ↔ _
  rw [originalGradedParabolic_eq_gradingPart,joined_entries μ F ho a ha]
  rw [and_iff_left (show 0 ∉ {z : ℂ | 0 ≤ z.re} → y = 0 from
    fun hn ↦ False.elim (hn (by simp)))]
  simp only [Set.mem_setOf_eq,Complex.sub_re,Complex.ofReal_re,sub_nonneg,not_le,
    block_lt μ hμ F hm ho a ha d hd h]

include hμ hm ho in
theorem joined_levi (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (h : (η) = d.lowestWeight) (x : L) (y : S) :
    ((J) (x,y)).val ∈ originalGradedLevi n (t) ↔
      ∀ i k, d.coordinateBlock i ≠ d.coordinateBlock k → (M) x i k = 0 := by
  change ((J) (x,y)).val ∈ (originalGradedLevi n (t)).toSubmodule ↔ _
  rw [originalGradedLevi_eq_gradingPart,joined_entries μ F ho a ha]
  rw [and_iff_left (show 0 ∉ {z : ℂ | z.re = 0} → y = 0 from
    fun hn ↦ False.elim (hn rfl))]
  have he := eq_of_order (u) d.coordinateBlock (block_lt μ hμ F hm ho a ha d hd h)
  simp only [Set.mem_setOf_eq,Complex.sub_re,Complex.ofReal_re,sub_eq_zero,he,ne_eq]

include hμ hm ho in
theorem joined_radical (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (h : (η) = d.lowestWeight) (x : L) (y : S) :
    ((J) (x,y)).val ∈ originalGradedRadical n (t) ↔
      (∀ i k, ¬ d.coordinateBlock k < d.coordinateBlock i → (M) x i k = 0) ∧ y = 0 := by
  change ((J) (x,y)).val ∈ (originalGradedRadical n (t)).toSubmodule ↔ _
  rw [originalGradedRadical_eq_gradingPart,joined_entries μ F ho a ha]
  simp only [Set.mem_setOf_eq,Complex.sub_re,Complex.ofReal_re,Complex.zero_re,sub_pos,
    block_lt μ hμ F hm ho a ha d hd h,lt_self_iff_false,not_false_eq_true,true_implies]

end LevelRefinement
end ClassicalFPP.SectionFour
