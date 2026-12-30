import AlgebraicFPP.Symplectic.EvaluationTrace
import Mathlib.Tactic.LinearCombination

/-! Twists at opposite continuous parameters, with a common half-density. -/
noncomputable section
open scoped ComplexConjugate TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData
open SectionFour CompactMultiplicity

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : NormalizedData P L) (Γ : PairConjugation P)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
local notation "q" => N.parabolicData.parabolic
local notation "π₀" => N.parabolicData.projection
local notation "X" => (N.parameterFunctor χ hP).obj Z
local notation "ev" => N.parameterEvaluation hP χ Z


/-- The two half-densities contribute exactly the parabolic trace if
the two twisted inducing actions are contragredient under conjugation. -/
theorem opposite_evaluation_trace
    (ψ : PairCharacter N.parabolicData.parabolicPair)
    (hsurj : Function.Surjective (π₀))
    (hl : ∀ Y, LinearMap.trace ℂ l (LieAlgebra.ad ℂ l Y) = 0)
    (hq : ∀ U ∈ q, Γ.lie U ∈ q)
    (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ)
    (hskew : ∀ (U V : q), Γ.lie U.val = V.val → ∀ x y,
      b (Z.action (π₀ V) x + ψ.differential V • x) y +
        b x (Z.action (π₀ U) y + χ.differential U • y) = 0)
    (U : q) (y : ((N.parameterFunctor ψ hP).obj Z).V) (x : (X).V) :
    let Y := (N.parameterFunctor ψ hP).obj Z
    let ε := N.parameterEvaluation hP ψ Z
    b (ε (Y.action (Γ.lie U.val) y)) (ev x) + b (ε y) (ev ((X).action U.val x)) =
      LinearMap.trace ℂ (q) (LieAlgebra.ad ℂ (q) U) * b (ε y) (ev x) := by
  intro Y ε
  let V : q := ⟨Γ.lie U.val, hq U.val U.property⟩
  have hc := trace_parabolic_conjugate Γ (q) hq U V rfl
  have hv := N.parameterEvaluation_action hP ψ Z V y
  have hu := N.parameterEvaluation_action hP χ Z U x
  change b (ε (Y.action V.val y)) (ev x) + _ = _
  have h := hskew U V rfl (N.parameterEvaluation hP ψ Z y) (ev x)
  rw [hv, hu, N.halfDensity_eq_parabolicTrace hsurj hl,
    N.halfDensity_eq_parabolicTrace hsurj hl, hc]
  simp only [map_add, map_smulₛₗ, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_conj] at h ⊢
  linear_combination h

end ClassicalFPP.OrdinaryInduction.NormalizedData
