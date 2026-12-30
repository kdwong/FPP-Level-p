import ClassicalFPP.SectionEightGradedLineCopies
import AlgebraicFPP.CharacterConstituentEvaluation
import AlgebraicFPP.TwoTypesFamily

/-! Multiplicity one and existence of the determinant constituent for a split grading. -/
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
open Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  {C : StarCoordinates D n} {z : Fin n → ℝ} (T : DiagonalChamber C z)
  {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  [R : P.pairCoordinates.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : OrdinaryInduction.NormalizedData P.pairCoordinates L)
  (hd : n = 2*r + δ) (hδ : δ ≤ 1)
  (hp : N.parabolicData.parabolic = C.splitParabolic hd)
  (hk : ∀ Y : P.k, ⁅C.splitElement hd,Y.val⁆ = 0 →
    Y.val ∈ N.parabolicData.ambientPair.inclusion.range)
  (hB : AlgebraicPointsSeparate B) (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (γ : PairCharacter L) (η : GroupLike ℂ (ℂ ⊗[ℝ] A))
  (hγ : (γ.value : B) = N.parabolicData.compact.coordinate (η : ℂ ⊗[ℝ] A))
open CartanPair WithConv
local notation "A₁" => ℂ ⊗[ℝ] A
local notation "ν" => N.parabolicData.compact.coordinate
local notation "κ₀" => MonoidHom.id (WithConv (B →ₐ[ℂ] ℂ))
local notation "S" a:arg => CategoryTheory.Functor.obj (N.parameterFunctor a P.preservesBracket) γ.line
local notation "ev" a:arg => N.parameterEvaluation P.preservesBracket a γ.line

variable {μ : CompactType A} (hμ : μ.dim = 1)
  (b : (Fin μ.dim → ℂ) ≃ₗ[ℂ] ℂ)
  (hb : ∀ (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) v,
    b (atPoint p μ.action v) = p (η : ℂ ⊗[ℝ] A) * b v)

include T hδ hp hk hB hA hγ hμ hb in
theorem graded_constituent (χ : PairCharacter N.parabolicData.parabolicPair)
    (hχ : (χ.value : B) = 1) (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) :
    μ.OccursOnce (S χ).coaction ∧
      ∃ J : HC.{0} R.pair, Simple J ∧ J.obj.IsSubquotient (S χ) ∧
        μ.Occurs (inCoordinates R J).coaction ∧ μ.OccursOnce (inCoordinates R J).coaction := by
  have hspan : N.parabolicData.parabolic.toSubmodule ⊔
      P.pairCoordinates.inclusion.range.toSubmodule = ⊤ := by
    change N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤
    rw [hp,show P.inclusion.range = P.k from P.range_eq_fixed]
    exact T.split_spans hd hδ
  haveI : Module.Finite ℂ γ.line.V := Module.Finite.of_surjective γ.coordinate.symm.toLinearMap
    γ.coordinate.symm.surjective
  have hb' (k : R.K) v : b (R.action μ.action k v) = R.point k (η : A₁) * b v := by
    rw [R.action_apply,hb]
  exact character_constituent_of_evaluation b η hb' ha (S χ)
    (N.finite_of_finite_fibre P.preservesBracket χ γ.line hspan)
    (γ.coordinate.toLinearMap.comp (ev χ))
    (N.line_separates P.preservesBracket γ.line γ.coordinate χ hspan)
    (T.line_copy N hd hδ hp hk hB hA γ η hγ hμ b hb χ hχ)

end DiagonalChamber

end ClassicalFPP.SectionEight
