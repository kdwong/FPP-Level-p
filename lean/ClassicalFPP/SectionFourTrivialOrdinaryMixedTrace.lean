import ClassicalFPP.SectionFourTrivialSplitMixedCharacter
import ClassicalFPP.OrdinaryInductionEvaluation

noncomputable section

open scoped ComplexConjugate

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (Z : Representations.{0} L) (χ₁ χ₂ : PairCharacter N.parabolicData.parabolicPair)

local notation:max "Std" χ:arg => ((N.parameterFunctor χ hP).obj Z)
local notation:max "ev" χ:arg => (N.parameterEvaluation hP χ Z)

/-- The evaluated sum of the two Lie actions is the prescribed trace times the mixed form. -/
def HasNormalizedMixedTrace
    (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ) (Y : N.parabolicData.parabolic) (T : ℝ) : Prop :=
    ∀ (x : (Std χ₁).V) (y : (Std χ₂).V),
    b (ev χ₁ ((Std χ₁).action Y.val x)) (ev χ₂ y) +
      b (ev χ₁ x) (ev χ₂ ((Std χ₂).action Y.val y)) =
      (T : ℂ) * b (ev χ₁ x) (ev χ₂ y)

/-- Opposite real scalar shifts cancel in the mixed inducing pairing,
leaving the parabolic trace. -/
theorem normalizedEvaluation_mixed_trace
    (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ) (Y : N.parabolicData.parabolic)
    (T : ℝ) (c : ℂ) (hc : conj c = c)
    (hDensity : N.halfDensity.differential Y = ((T / 2 : ℝ) : ℂ))
    (hχ₁ : χ₁.differential Y = -c) (hχ₂ : χ₂.differential Y = c)
    (hskew : ∀ x y, b (Z.action (N.parabolicData.projection Y) x) y +
      b x (Z.action (N.parabolicData.projection Y) y) = 0)
    : HasNormalizedMixedTrace N hP Z χ₁ χ₂ b Y T := by
  intro x y
  let x₀ := ev χ₁ x
  let y₀ := ev χ₂ y
  let A₀ := Z.action (N.parabolicData.projection Y)
  have hShift₁ : N.halfDensity.differential Y + χ₁.differential Y = ((T / 2 : ℝ) - c) :=
    (congrArg₂ (· + ·) hDensity hχ₁).trans (sub_eq_add_neg _ _).symm
  have hShift₂ : N.halfDensity.differential Y + χ₂.differential Y = ((T / 2 : ℝ) + c) :=
    congrArg₂ (· + ·) hDensity hχ₂
  have h₁ : ev χ₁ ((Std χ₁).action Y.val x) = A₀ x₀ + ((T / 2 : ℝ) - c) • x₀ :=
    (N.parameterEvaluation_action hP χ₁ Z Y x).trans
      (congrArg (fun z : ℂ ↦ A₀ x₀ + z • x₀) hShift₁)
  have h₂ : ev χ₂ ((Std χ₂).action Y.val y) = A₀ y₀ + ((T / 2 : ℝ) + c) • y₀ :=
    (N.parameterEvaluation_action hP χ₂ Z Y y).trans
      (congrArg (fun z : ℂ ↦ A₀ y₀ + z • y₀) hShift₂)
  exact (congrArg₂ (· + ·) (congrArg (fun z ↦ b z y₀) h₁) (congrArg (b x₀) h₂)).trans
    (splitMixedPairing_trace_of_two_shifts b A₀ x₀ y₀ T c hc (hskew x₀ y₀))

end ClassicalFPP.SectionFour
