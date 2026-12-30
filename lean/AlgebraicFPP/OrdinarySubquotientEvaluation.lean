import SharedGK.Modules.Basic
import AlgebraicFPP.SubquotientCompactEvaluation
import ClassicalFPP.OrdinaryCompactEvaluation

/-! Compact types in subquotients of ordinary induction. -/
noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open LieAlgebra CategoryTheory Representations
open ClassicalFPP.SectionFour
namespace OrdinaryInduction.NormalizedData

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀}
    [R : P.pairCoordinates.Presentation]
    {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {L : GKCoordinates B l} [L.Presentation]
    (N : NormalizedData P.pairCoordinates L)
    (hP : EnvelopingCoaction.PreservesBracket P.pairCoordinates.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)

/-- Evaluation of an occurring compact type is nonzero in the inducing module.
It intertwines the compact Lie algebra on the intersection with the parabolic. -/
theorem compact_evaluation
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔
      P.pairCoordinates.inclusion.range.toSubmodule = ⊤)
    (X : GK.{0} R.pair) (hs : X.IsSubquotient ((N.parameterFunctor χ hP).obj Z))
    (τ : CompactType A₀)
    (hτ : τ.Occurs (Representations.coaction (P := P.pairCoordinates) (R := R) X)) :
    let T := P.compactTypePairLift hA τ
    ∃ f : T.V →ₗ[ℂ] Z.V, f ≠ 0 ∧
      ∀ (H : P.k) (h : H.val ∈ N.parabolicData.parabolic) v,
        f (T.action H v) =
          (pairCharacterTwist χ (N.inflationFunctor.obj Z)).action ⟨H.val,h⟩ (f v) := by
  intro T
  let ε := N.parameterEvaluation hP χ Z
  obtain ⟨f,hf,he⟩ := ABPTV.compact_evaluation_of_subquotient
    (P := P) (R := R) ha hA X _ hs ε
    (fun U _ _ c j hz ↦ N.parameterEvaluation_compactMap_eq_zero hP χ Z hspan j hz) τ hτ
  refine ⟨ε.comp f,hf,?_⟩
  intro H h v
  exact (congrArg ε (he H v)).trans
    ((N.parameterEvaluation_intertwinesRestriction hP χ Z).1 ⟨H.val,h⟩ (f v))

end OrdinaryInduction.NormalizedData
end ClassicalFPP
