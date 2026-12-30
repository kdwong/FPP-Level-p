import AlgebraicFPP.Symplectic.TraceConjugation
import ClassicalFPP.OrdinaryInductionEvaluation
import ClassicalFPP.OrdinaryParabolicAdjointTrace

/-! The two half-density terms add to the parabolic adjoint trace. -/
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

/-- For a surjective projection onto a unimodular Levi algebra the
radical trace is the adjoint trace on the entire parabolic. -/
theorem halfDensity_eq_parabolicTrace (hsurj : Function.Surjective (π₀))
    (hl : ∀ Y, LinearMap.trace ℂ l (LieAlgebra.ad ℂ l Y) = 0) (U : q) :
    N.halfDensity.differential U =
      (1 / 2 : ℂ) * LinearMap.trace ℂ (q) (LieAlgebra.ad ℂ (q) U) := by
  letI : FiniteDimensional ℂ l := Module.Finite.of_surjective (π₀).toLinearMap hsurj
  obtain ⟨s, hs⟩ := (π₀).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsurj)
  have he := N.parabolicData.trace_ad_eq_radical_add_levi s
    (fun Y ↦ LinearMap.congr_fun hs Y) U
  rw [hl, add_zero] at he
  rw [N.halfTrace, he]

/-- The evaluated infinitesimal actions of complementary conjugate
directions satisfy the normalized trace identity at zero parameter. -/
theorem zero_parameter_evaluation_trace
    (hsurj : Function.Surjective (π₀))
    (hl : ∀ Y, LinearMap.trace ℂ l (LieAlgebra.ad ℂ l Y) = 0)
    (hq : ∀ U ∈ q, Γ.lie U ∈ q) (hχ : ∀ U, χ.differential U = 0)
    (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ)
    (hskew : ∀ (U V : q), Γ.lie U.val = V.val → ∀ x y,
      b (Z.action (π₀ V) x) y + b x (Z.action (π₀ U) y) = 0)
    (U : q) (x y : (X).V) :
    b (ev ((X).action (Γ.lie U.val) x)) (ev y) + b (ev x) (ev ((X).action U.val y)) =
      LinearMap.trace ℂ (q) (LieAlgebra.ad ℂ (q) U) * b (ev x) (ev y) := by
  let V : q := ⟨Γ.lie U.val, hq U.val U.property⟩
  have hc := trace_parabolic_conjugate Γ (q) hq U V rfl
  have hv := N.parameterEvaluation_action hP χ Z V x
  have hu := N.parameterEvaluation_action hP χ Z U y
  change b (ev ((X).action V.val x)) (ev y) + _ = _
  rw [hv, hu, hχ, hχ, add_zero, add_zero,
    N.halfDensity_eq_parabolicTrace hsurj hl,
    N.halfDensity_eq_parabolicTrace hsurj hl, hc]
  simp only [map_add, map_smulₛₗ, RingHom.id_apply, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_conj]
  rw [add_add_add_comm, hskew U V rfl, zero_add]
  ring

end ClassicalFPP.OrdinaryInduction.NormalizedData
