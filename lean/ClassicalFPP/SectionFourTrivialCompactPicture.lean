import ClassicalFPP.SectionFourLemma47Reciprocity
import ClassicalFPP.SectionFourLemma47SplitDeterminantParameter
import ClassicalFPP.OrdinaryCompactFixedFibre
import ClassicalFPP.OrdinaryCompactSmoothComparison

/-! The common compact representation for the enlarged standard family. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule WithConv
  ClassicalFPP.RationalComodule
open scoped TensorProduct Manifold

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SectionFour

private local instance realModule (U : Type*) [AddCommGroup U] [Module ℂ U] : Module ℝ U :=
  Module.restrictScalars ℝ ℂ U

private local instance realScalarTower (U : Type*) [AddCommGroup U] [Module ℂ U] :
    IsScalarTower ℝ ℂ U := IsScalarTower.restrictScalars ℝ ℂ U

variable {n : ℕ} {J : Type} [Fintype J] (w : Fin n → ℝ) (d : J → ℝ)

private local instance compactPictureRealKilling : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance compactPictureComplexKilling :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "K" => originalSymplecticCartanPair n
local notation "N" => lemma47SplitNormalizedData (n := n) w
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "χ" t => lemma47SplitDeterminantParameters (n := n) w d t

/-- Evaluation on the fixed compact coefficient identifies the compact
representations at all continuous determinant parameters. -/
theorem lemma47Split_exists_compactEquiv_of_parameters
    (Z : Representations (lemma47SplitLeviPair (n := n) w)) (s t : J → ℂ) :
    let S := ((N).parameterFunctor (χ s) (K).preservesBracket).obj Z
    let T := ((N).parameterFunctor (χ t) (K).preservesBracket).obj Z
    letI := S.coaction
    letI := T.coaction
    ∃ j : Hom ℂ A S.V T.V, Function.Bijective j ∧
      ∀ x, (N).parameterEvaluation (K).preservesBracket (χ t) Z (j x) =
        (N).parameterEvaluation (K).preservesBracket (χ s) Z x := by
  exact (N).exists_parameterCompactEquiv_of_fixed_fibre (K).preservesBracket (χ s) Z (χ t)
    (by rfl) (by rfl)
    (fun _ _ _ c ↦ lemma47SplitParameterEvaluation_bijective w (χ s) Z c)
    (fun _ _ _ c ↦ lemma47SplitParameterEvaluation_bijective w (χ t) Z c)

/-- On compatible separating compact evaluations, the multiplicity
spaces of the normalized split flag coincide with those in the smooth
compact picture used for the standard intertwining operators. -/
theorem lemma47Split_exists_smoothCompactMultiplicityEquiv
    (Z : Representations (lemma47SplitLeviPair (n := n) w)) (t : J → ℂ)
    {G L E H : Type} [Group G] [Group L] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [ChartedSpace H G]
    (I : ModelWithCorners ℝ E H) (i : L →* G)
    (ε : G →* WithConv (A →ₐ[ℂ] ℂ))
    (η : L →* WithConv ((ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w) →ₐ[ℂ] ℂ))
    (hcompat : ∀ k, (ε (i k)).ofConv = (η k).ofConv.comp
      (lemma47SplitCompactComplexRestriction (n := n) w).toAlgHom)
    (hη : SeparatingPointFamily fun k ↦ (η k).ofConv)
    {U : Type} [AddCommGroup U] [Module ℂ U] (c : TauCeti.Comodule ℂ A U)
    (hU : Module.Finite ℂ U)
    (hμ : IsSmoothFiniteRepresentation (I := I) hU ((pointRepresentation c).comp ε)) :
    let S := ((N).parameterFunctor (χ t) (K).preservesBracket).obj Z
    letI := c
    letI := S.coaction
    let μ : Representation ℂ G U := (pointRepresentation c).comp ε
    let σ : Representation ℂ L Z.V := (pointRepresentation Z.coaction).comp η
    ∃ F : Hom ℂ A U S.V ≃ₗ[ℂ]
        μ.IntertwiningMap (smoothLocallyFinitePart I (Representation.coind i σ)).toRepresentation,
      ∀ f u, (F f u).val.val 1 = (N).parameterEvaluation (K).preservesBracket (χ t) Z (f u) :=
  (N).exists_parameterSmoothCompactMultiplicityEquiv (K).preservesBracket (χ t) Z
    I i ε η hcompat hη c hU hμ (by rfl) (lemma47SplitParameterEvaluation_bijective w (χ t) Z c)

end ClassicalFPP.SectionFour
