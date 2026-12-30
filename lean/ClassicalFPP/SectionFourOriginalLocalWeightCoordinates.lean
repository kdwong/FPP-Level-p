import ClassicalFPP.SectionFourOriginalLocalReversalLowest
import ClassicalFPP.SectionFourContentLevelProductAxes
import ClassicalFPP.SectionFourOriginalDirectionalTransfer

/-! Exact local coordinates of the actual twisted compact Levi weights. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (C : BottomLayerCartan (originalNativeCompactWeightData n)
    (originalContentParabolic n μ hμ hc))
local notation "c" => signedContent μ
local notation "ψ" => originalNativeCompactWeightCoordinates n

theorem originalContentTwistedWeight_top_coordinate
    (a : ℝ) (ha : 0 < a) (ν : Fin n → ℤ)
    (t : Fin (contentLevelIndexSet c a).card) :
    ψ (originalContentTwistedWeight n μ hμ hc C ν) (contentLevelIndex c a t) =
      ((contentLocalTwistedWeight c a ν).top t : ℂ) := by
  rw [originalContentTwistedWeight_coordinates, contentLevelIndex_level c a t,
    gradingSign_of_pos ha]
  simp only [contentLocalTwistedWeight, Int.cast_one, mul_one]
  push_cast
  ring

theorem originalContentTwistedWeight_bottom_coordinate
    (a : ℝ) (ha : 0 < a) (ν : Fin n → ℤ)
    (t : Fin (contentLevelIndexSet c (-a)).card) :
    ψ (originalContentTwistedWeight n μ hμ hc C ν) (contentNegativeLevelIndex c a t) =
      -((contentLocalTwistedWeight c a ν).bottom t : ℂ) := by
  rw [originalContentTwistedWeight_coordinates, contentNegativeLevelIndex_level c a t,
    gradingSign_of_neg (neg_neg_of_pos ha)]
  simp only [contentLocalTwistedWeight, Int.cast_neg, Int.cast_one, mul_neg, mul_one]
  push_cast
  ring

/-- The full complementary highest weight is unchanged when the
original ambient row is unchanged away from the chosen absolute level. -/
theorem originalContentTwistedWeight_complement_coordinates
    (a : ℝ) (ha : 0 < a) (ν ρ : Fin n → ℤ)
    (hout : ∀ i, |c i| ≠ a → ν i = ρ i)
    (t : Fin (contentLocalComplementSet c a).card) :
    ψ (originalContentTwistedWeight n μ hμ hc C ν)
        ((contentLocalProductAxes c a ha).symm (.inr t)) =
      ψ (originalContentTwistedWeight n μ hμ hc C ρ)
        ((contentLocalProductAxes c a ha).symm (.inr t)) := by
  rw [originalContentTwistedWeight_coordinates, originalContentTwistedWeight_coordinates,
    hout _ (contentLocalProductAxes_complement c a ha t)]

section LocalShift

variable {m : ℕ} (b : Fin m → ℝ) (a : ℝ) (ha : 0 < a)
  (ν : Fin m → ℤ) (ε : UnitaryDirection)
  (i : Fin (contentLevelIndexSet b a).card)
  (j : Fin (contentLevelIndexSet b (-a)).card)

include ha

private theorem local_top_bottom_ne
    (s : Fin (contentLevelIndexSet b a).card)
    (t : Fin (contentLevelIndexSet b (-a)).card) :
    contentLevelIndex b a s ≠ contentNegativeLevelIndex b a t := by
  intro h
  have he := congrArg b h
  rw [contentLevelIndex_level b a s, contentNegativeLevelIndex_level b a t] at he
  linarith

/-- A directional change on the actual two original axes is precisely
the prescribed local unitary directional change. -/
theorem contentLocalTwistedWeight_directional_top
    (t : Fin (contentLevelIndexSet b a).card) :
    (contentLocalTwistedWeight b a (unfoldedDirectionalWeight ν ε
      (contentLevelIndex b a i) (contentNegativeLevelIndex b a j))).top t =
        ((contentLocalTwistedWeight b a ν).shift ε i j).top t := by
  have hcross := local_top_bottom_ne b a ha t j
  have heq : contentLevelIndex b a t = contentLevelIndex b a i ↔ t = i :=
    (contentLevelIndex b a).injective.eq_iff
  cases ε <;> by_cases ht : t = i <;>
    simp_all [unfoldedDirectionalWeight, contentLocalTwistedWeight,
      raisedPair, loweredPair, UnitaryWeight.shift] <;>
    push_cast <;> ring

theorem contentLocalTwistedWeight_directional_bottom
    (t : Fin (contentLevelIndexSet b (-a)).card) :
    (contentLocalTwistedWeight b a (unfoldedDirectionalWeight ν ε
      (contentLevelIndex b a i) (contentNegativeLevelIndex b a j))).bottom t =
        ((contentLocalTwistedWeight b a ν).shift ε i j).bottom t := by
  have hcross := (local_top_bottom_ne b a ha i t).symm
  have heq : contentNegativeLevelIndex b a t = contentNegativeLevelIndex b a j ↔ t = j :=
    (contentNegativeLevelIndex_injective b a).eq_iff
  cases ε <;> by_cases ht : t = j <;>
    simp_all [unfoldedDirectionalWeight, contentLocalTwistedWeight,
      raisedPair, loweredPair, UnitaryWeight.shift] <;>
    push_cast <;> ring

theorem unfoldedDirectionalWeight_outside_local_level
    (k : Fin m) (hk : |b k| ≠ a) :
    unfoldedDirectionalWeight ν ε (contentLevelIndex b a i)
      (contentNegativeLevelIndex b a j) k = ν k := by
  have ht : k ≠ contentLevelIndex b a i := by
    intro he
    apply hk
    rw [he, contentLevelIndex_level b a i, abs_of_pos ha]
  have hb : k ≠ contentNegativeLevelIndex b a j := by
    intro he
    apply hk
    rw [he, contentNegativeLevelIndex_level b a j, abs_neg, abs_of_pos ha]
  cases ε <;> simp [unfoldedDirectionalWeight, raisedPair, loweredPair, ht, hb]

end LocalShift

private theorem unitary_weight_ext {p q : ℕ} {α β : UnitaryWeight p q}
    (ht : α.top = β.top) (hb : α.bottom = β.bottom) : α = β := by
  cases α
  cases β
  simp_all

/-- The change on the two original axes gives the prescribed change on the folded rows. -/
theorem contentLocalTwistedWeight_directional {n : ℕ} (s : Fin n → ℝ)
    (a : ℝ) (ha : 0 < a) (μ : Fin n → ℤ) (ε : UnitaryDirection)
    (i : Fin (contentLevelIndexSet s a).card) (j : Fin (contentLevelIndexSet s (-a)).card) :
    contentLocalTwistedWeight s a
        (unfoldedDirectionalWeight μ ε (contentLevelIndex s a i) (contentNegativeLevelIndex s a j)) =
      (contentLocalTwistedWeight s a μ).shift ε i j := by
  apply unitary_weight_ext
  · exact funext (contentLocalTwistedWeight_directional_top s a ha μ ε i j)
  · exact funext (contentLocalTwistedWeight_directional_bottom s a ha μ ε i j)

end ClassicalFPP.SectionFour
