import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.FibrePointEquiv
import ClassicalFPP.SectionFourTrivialOriginalMixedNormalization

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule Representation WithConv CategoryTheory
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ} {J : Type} [Fintype J] (d : Fin n → ℝ) (l : J → ℝ)

local notation "G" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "K₀" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] K₀
local notation "P" => originalSymplecticCartanPair n
local notation "K" => WithConv (K₀ →ₐ[ℝ] ℝ)
local notation "κ" => complexPointHom K₀
local notation:max "ρ" c:arg => ((pointRepresentation c).comp κ)
local notation "q" => lemma47SplitParabolicMatrixLie (S := ℝ) d
local notation "qC" => lemma47OriginalSplitParabolicLie n d
local notation "L" => lemma47SplitLeviPair (n := n) d
local notation "N" => lemma47SplitNormalizedData (n := n) d
local notation:max "χ" t:arg => (lemma47SplitDeterminantParameters (n := n) d l t)

variable (Z : Representations.{0} (lemma47SplitLeviPair (n := n) d)) (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ)

local notation:max "S" t:arg => splitMixedStandard d l Z t
local notation:max "ev" t:arg => splitMixedEvaluation d l Z t
local notation:max "rT" Y:arg => lemma47SplitRealParabolicTangent d Y

open private splitMixedFibre from ClassicalFPP.SectionFourTrivialSplitMixedFibre
set_option allowUnsafeReducibility true in
attribute [local reducible] splitMixedFibre evaluatedNormalizedInduction
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

set_option cleanup.letToHave false in
set_option maxHeartbeats 650000 in
/-- The mixed form at opposite real parameters is normalized by a
positive compact reference form and is invariant for the two original
ordinary actions. -/
theorem exists_splitStandard_algebraicMixedNormalization
    (t : J → ℂ) (ht : ∀ j, conj (t j) = t j)
    (hs : b.IsSymm) (hb : ∀ x ≠ 0, 0 < (b x x).re)
    (hskew : ∀ (Y : q) (x y : Z.V),
      b (Z.action ((N).parabolicData.projection (rT Y)) x) y +
        b x (Z.action ((N).parabolicData.projection (rT Y)) y) = 0) :
    HasOriginalMixedNormalization (S (-t)) (S t) := by
  let X := S (-t)
  let Y := S t
  let hκ := compactOriginalRealPoints_separating_family n
  refine ((N).exists_parameterPointEquiv_of_fixed_fibre (P).preservesBracket (χ t) Z (χ (-t))
    κ rfl rfl
    (fun _ _ _ c ↦ lemma47SplitParameterEvaluation_bijective d (χ t) Z c)
    (fun _ _ _ c ↦ lemma47SplitParameterEvaluation_bijective d (χ (-t)) Z c)).elim fun E he ↦ ?_
  have hsep : ∀ x : X.V, (∀ k : K, ev (-t) (ρ X.coaction k x) = 0) → x = 0 :=
    (N).parameterEvaluation_separating_compact_translates (P).preservesBracket Z
      (lemma47_original_parabolic_compact_tangent_span n d) κ hκ (χ (-t))
  exact hasOriginalMixedNormalization_of_parabolicTrace d X Y (ev (-t)) (ev t) b
    hs hb E he hsep (fun U x y ↦ splitParameterEvaluation_mixedTrace d l Z b t ht hskew U x y)

end ClassicalFPP.SectionFour
