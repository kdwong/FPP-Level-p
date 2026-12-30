import ClassicalFPP.SectionFourTrivialSplitMixedCharacter
import ClassicalFPP.SectionFourTrivialOrdinaryMixedTrace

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

local notation:max "rT" Y:arg => lemma47SplitRealParabolicTangent d Y

set_option cleanup.letToHave false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
/-- The normalized evaluation converts the two real inducing
differentials into the real parabolic adjoint trace. -/
theorem splitParameterEvaluation_mixedTrace
    (t : J → ℂ) (ht : ∀ j, conj (t j) = t j)
    (hskew : ∀ (Y : q) (x y : Z.V),
      b (Z.action ((N).parabolicData.projection (rT Y)) x) y +
        b x (Z.action ((N).parabolicData.projection (rT Y)) y) = 0)
    (Y : q) :
    HasNormalizedMixedTrace («P» := (P).pairCoordinates) («L» := L)
      (N) (P).preservesBracket Z (χ (-t)) (χ t) b (rT Y)
      (LinearMap.trace ℝ q (LieAlgebra.ad ℝ q Y)) := by
  let Y₀ := rT Y
  let T := LinearMap.trace ℝ q (LieAlgebra.ad ℝ q Y)
  let c := (χ t).differential Y₀
  have hc : conj c = c := splitMixedCharacter_real_on_realTangent d l t ht Y
  have hDensity : (N).halfDensity.differential Y₀ = ((T / 2 : ℝ) : ℂ) :=
    lemma47SplitRealParabolicTangent_halfDensity d Y
  have hneg : (χ (-t)).differential Y₀ = -c :=
    splitMixedCharacter_neg_differential d l t Y₀
  have hskew₀ (x y : Z.V) :
      b (Z.action ((N).parabolicData.projection Y₀) x) y +
        b x (Z.action ((N).parabolicData.projection Y₀) y) = 0 := hskew Y x y
  refine normalizedEvaluation_mixed_trace («P» := (P).pairCoordinates) («L» := L)
    (N) (P).preservesBracket Z (χ (-t)) (χ t) b Y₀ T c hc hDensity hneg rfl ?_
  exact hskew₀

end ClassicalFPP.SectionFour
