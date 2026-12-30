import ClassicalFPP.SectionEightOrdinaryFullCharacter
import ClassicalFPP.SectionEightGradedLineCopies
import ClassicalFPP.OrdinaryLineLift
import ClassicalFPP.OrdinaryLineSeparation

/-! Central character of the split ordinary series induced from a line. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
namespace DiagonalChamber
open RationalComodule Langlands.HarishChandra ABPTV CategoryTheory
open StarCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  {C : StarCoordinates D n} {z : Fin n → ℝ} (T : DiagonalChamber C z)
  {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  [R : P.pairCoordinates.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : OrdinaryInduction.NormalizedData P.pairCoordinates L)
  (hd : n = 2*(r+1) + δ) (hδ : δ ≤ 1)
  (hp : N.parabolicData.parabolic = C.splitParabolic hd)

include hδ hp in
theorem graded_character (γ : PairCharacter L)
    (χ : PairCharacter N.parabolicData.parabolicPair) (t : ℂ) (ξ : Fin (r+1) → ℝ)
    (hK : ∀ a : ℂ ⊗[ℝ] A, a * a = a → a = 0 ∨ a = 1)
    (hα : ∀ Y : N.parabolicData.parabolic,
      N.lineExponent γ.line γ.coordinate χ Y =
        splitExponent δ ξ (C.axial hd Y.val) + C.residualTrace hd t Y.val) :
    HasInfinitesimalCharacter ((N.parameterFunctor χ P.preservesBracket).obj γ.line).action
      (T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd t ξ)) := by
  have hspan : N.parabolicData.parabolic.toSubmodule ⊔
      P.pairCoordinates.inclusion.range.toSubmodule = ⊤ := by
    change N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤
    rw [hp,show P.inclusion.range = P.k from P.range_eq_fixed]
    exact T.split_spans hd hδ
  let f := N.parameterEvaluation P.preservesBracket χ γ.line
  refine T.ordinary_full_character hd hδ t ξ _ (γ.coordinate.toLinearMap.comp f) hK
    (N.line_separates P.preservesBracket γ.line γ.coordinate χ hspan) ?_
  intro Z v
  let W : N.parabolicData.parabolic := ⟨Z.val,by rw [hp]; exact Z.property⟩
  exact (N.parameter_line P.preservesBracket γ.line γ.coordinate χ W v).trans
    (congrArg (· * γ.coordinate (f v)) (hα W))

end DiagonalChamber

end ClassicalFPP.SectionEight
