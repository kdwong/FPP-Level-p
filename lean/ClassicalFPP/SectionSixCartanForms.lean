import AlgebraicFPP.HCHermitianCriterion
import AlgebraicFPP.HCRealPointHermitianPairForm
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionSixTwist
import ClassicalFPP.SectionSixHermitianCartan

/-! The real-character Hermitian criterion for a selected algebraic module. -/

noncomputable section
open Langlands.HarishChandra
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
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation]

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "θ" => complexificationLieEquiv P.theta

/-- The isomorphism to the Cartan twist gives a nondegenerate invariant
form on the algebraic pair by Theorem 2.4. -/
theorem cartan_form
    (hP : P.AdjointDefinedOverReal)
    (hsep : SeparatingPointFamily fun k : A →ₐ[ℝ] ℝ ↦ complexPoint A k)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (J : Representations.{0} P.pairCoordinates)
    (hirr : J.IsIrreducible) (hadm : J.IsHarishChandra)
    (hχ : ∃ C : PositiveCartan 𝔤, C.HasRealInfinitesimalCharacter J.action)
    (hT : TwistInvariant J (θ)) :
    ∃ F : J.InvariantHermitianForm (P.pairCoordinatesConjugation hP), F.toForm.Nondegenerate := by
  let X : HC.{0} ρP.pair := ⟨J, J.isHC_iff.mpr hadm⟩
  obtain ⟨C, hχ⟩ := hχ
  obtain ⟨T, hk, hT⟩ := hT
  have ht : ABPTV.IsIsomorphicToCartanTwist (P := P) ρP X := by
    refine ⟨T, hk, ?_⟩
    intro Y v
    have h := hT ((1 : ℂ) ⊗ₜ[ℝ] (P.theta Y)) v
    rw [complexificationLieEquiv_tmul, P.isCartan.1 Y] at h
    exact h
  obtain ⟨H, hn⟩ := (h24 X C ((ABPTV.simple_iff_irreducible (P := P) ρP X).mpr hirr) hχ).mp ht
  exact ⟨H.toPairForm X hP hsep, hn⟩

theorem cartan_fixes_inclusion (P : CartanPair A g₀) [ρP : P.pairCoordinates.Presentation]
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :
    complexificationLieEquiv P.theta (P.pairCoordinates.inclusion D) = P.pairCoordinates.inclusion D := by
  apply P.complexificationTheta_fixed
  have hr : P.inclusion.range = P.k := P.range_eq_fixed
  rw [← hr]
  exact ⟨D, rfl⟩

end ClassicalFPP.SectionSix
