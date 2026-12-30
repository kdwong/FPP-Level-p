import AlgebraicFPP.Symplectic.SplitLevelProduct
import AlgebraicFPP.Symplectic.SplitProductEntries
import AlgebraicFPP.Symplectic.SplitIntervalGrade
import ClassicalFPP.SectionFourContentStagesLie

/-! Restriction of a single-level refinement to the two original
Levi factors. Its adjoint action on the complementary summand vanishes. -/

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

open private bump from AlgebraicFPP.Symplectic.SplitIntervalGrade

theorem exterior {F : ℝ → ℝ} {a x : ℝ} (ha : 0 < a) (ho : ∀ z, F (-z) = -F z)
    (hx : |F x| ≠ a) : refineLevel F a x = refineLevel id a (F x) := by
  have h₁ : F x ≠ a := by
    intro he
    exact hx ((abs_of_nonneg (by linarith : 0 ≤ F x)).trans he)
  have h₂ : -F x ≠ a := by
    intro he
    exact hx ((abs_of_nonpos (by linarith : F x ≤ 0)).trans he)
  simp only [refineLevel,bump,ho,id_eq,if_neg h₁,if_neg h₂]

variable {n : ℕ} (c : Fin n → ℝ) (F : ℝ → ℝ) (ho : ∀ x, F (-x) = -F x)
  (a : ℝ) (ha : 0 < a)
local notation "s" => F ∘ c
local notation "t" => refineLevel F a ∘ c
local notation "p" => (contentLevelIndexSet s a).card
local notation "q" => (contentLevelIndexSet s (-a)).card
local notation "m" => p + q
local notation "r" => (contentLocalComplementSet s a).card
local notation "e" => contentLocalProductAxes s a ha
local notation "s₂" => s ∘ (contentLocalProductAxes s a ha).symm ∘ Sum.inr
local notation "S" => originalRotationLeviLie r (s₂)
local notation "J" => contentLeviProductLieEquiv s (e) (contentLocalProductAxes_abs_disjoint s a ha)
local notation "j" => LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n s)
local notation "E" => splitLevelProduct s a ha
local notation "u" => fun i : Fin m ↦ compactFactorSigns p q i * t ((e).symm (.inl i))

include ho in
theorem refined_central (y : S) :
    ⁅((E).symm ((j) (originalNativeFullCartanParameter n (t)))).2,y⁆ = 0 := by
  have h₂ : (t) ∘ (e).symm ∘ Sum.inr = refineLevel id a ∘ (s₂) := by
    funext i
    exact exterior ha ho (contentLocalProductAxes_complement (s) a ha i)
  apply Subtype.ext
  change ⁅((E).symm ((j) (originalNativeFullCartanParameter n (t)))).2.val,y.val⁆ = 0
  rw [splitLevelProduct_second,h₂,originalNativeParameterElement_centralizer]
  exact originalGradedLevi_le_contentTransform r (s₂) (refineLevel id a)
    (odd (F := id) (fun _ ↦ rfl) a) y.property

include ho in
theorem refined_entries (U : Set ℂ) (x : Matrix (Fin m) (Fin m) ℂ) (y : S) :
    ((E) (x,y)).val ∈ originalGradingPart n (t) U ↔
      (∀ i k, ((u) i : ℂ) - ((u) k : ℂ) ∉ U → x i k = 0) ∧ (0 ∉ U → y = 0) :=
  split_product_entries (s) (t) (E) (u) (splitLevelProduct_first (s) a ha (t))
    (refined_central c F ho a ha) U x y

end LevelRefinement
end ClassicalFPP.SectionFour
