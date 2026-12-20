import ClassicalFPP.SectionFourTrivialRelativeWallPair
import ClassicalFPP.SectionFourTrivialStageCharacter
import ClassicalFPP.SectionFourTrivialFineWallCompactInclusion

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

variable {n : ℕ}

local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) (I := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "r" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation:max "P" a:arg => lemma47SplitParabolicPair a

/-- The original and intermediate compact Levis are both algebraic compact
subgroups of the moving Levi, with their original inclusions. -/
theorem exists_trivialLineMoving_compactRefinements
    (x : Fin n → ℝ) (E : Finset (Fin n))
    (href : ∀ a b : Ax, w (trivialLineMovingGrading E) a < w (trivialLineMovingGrading E) b →
      w x a < w x b) :
    let d := trivialLineMovingGrading E
    let y := trivialLineIntermediateSplit x E
    ∃ (q₀ : (B d) →ₐc[ℂ] (B x)) (q₁ : (B d) →ₐc[ℂ] (B y)),
      q₀.comp (r d) = r x ∧ q₁.comp (r d) = r y := by
  intro d y
  have hpart (a b : Ax) (h : w x a = w x b) : w d a = w d b := by
    rcases lt_trichotomy (w d a) (w d b) with hlt | heq | hgt
    · exact ((href a b hlt).ne h).elim
    · exact heq
    · exact ((href b a hgt).ne h.symm).elim
  obtain ⟨q₀, h₀⟩ := exists_lemma47SplitCompactRefinement x d hpart
  obtain ⟨q₁, h₁⟩ := exists_lemma47SplitCompactRefinement y d
    (fun a b h ↦ hpart a b ((trivialLineIntermediate_signed_eq x E href a b).mp h))
  exact ⟨q₀, q₁, h₀, h₁⟩

end ClassicalFPP.SectionFour
