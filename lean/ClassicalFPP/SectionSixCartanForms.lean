import ClassicalFPP.SectionSixTwist
import ClassicalFPP.SectionSixHermitianCartan
import ClassicalFPP.RealPointHermitianPairForm

/-! The real-character Hermitian criterion for a selected algebraic module. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra
variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A g₀}

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "θ" => complexificationLieEquiv P.theta

/-- The isomorphism to the Cartan twist gives a nondegenerate invariant
form on the algebraic pair by Theorem 2.4. -/
theorem cartan_form
    (hP : P.AdjointDefinedOverReal)
    (hsep : SeparatingPointFamily fun k : A →ₐ[ℝ] ℝ ↦ complexPoint A k)
    (h24 : HarishChandraAction.HermitianCriterionStatement.{0,0,0} P)
    (J : GKModule.{0} P.pairCoordinates)
    (hirr : J.IsIrreducible) (hadm : J.IsHarishChandra)
    (hχ : ∃ C : PositiveCartan 𝔤, C.HasRealInfinitesimalCharacter J.action)
    (hT : TwistInvariant J (θ)) :
    ∃ F : J.InvariantHermitianForm (P.pairCoordinatesConjugation hP), F.toForm.Nondegenerate := by
  let X : HarishChandraAction P J.V :=
    ⟨J.coaction, J.action, hadm⟩
  obtain ⟨C, hχ⟩ := hχ
  obtain ⟨T, hk, hT⟩ := hT
  have ht : X.IsIsomorphicToCartanTwist := by
    refine ⟨T, hk, ?_⟩
    intro Y v
    have h := hT ((1 : ℂ) ⊗ₜ[ℝ] (P.theta Y)) v
    rw [complexificationLieEquiv_tmul, P.isCartan.1 Y] at h
    exact h
  obtain ⟨H, hn⟩ := (h24 J.V X C hirr hχ).mp ht
  exact ⟨H.toPairForm X hP hsep, hn⟩

theorem cartan_fixes_inclusion (P : CartanPair A g₀)
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :
    complexificationLieEquiv P.theta (P.pairCoordinates.inclusion D) = P.pairCoordinates.inclusion D := by
  apply P.complexificationTheta_fixed
  have hr : P.inclusion.range = P.k := P.range_eq_fixed
  rw [← hr]
  exact ⟨D, rfl⟩

end ClassicalFPP.SectionSix
