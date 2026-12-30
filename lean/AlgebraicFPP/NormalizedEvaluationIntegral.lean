import AlgebraicFPP.Symplectic.EvaluationTrace
import AlgebraicFPP.EvaluationIntegral
import AlgebraicFPP.OppositeCompactIntegral

/-! Invariant integration for normalized induction from a unimodular Levi algebra. -/

noncomputable section

open WithConv
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 810000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

open RationalComodule SectionFour CompactMultiplicity
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : NormalizedData P L) (Γ : PairConjugation P)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)

local notation "q" => N.parabolicData.parabolic
local notation "π₀" => N.parabolicData.projection
local notation "ev" => N.parameterEvaluation hP χ Z

/-- If the differential of the split character vanishes, the two
normalizing terms give exactly the parabolic adjoint trace. Compact
integration then carries a positive inducing form to the normalized
induction. -/
theorem hasPositiveEvaluationForm_of_unimodular_levi
    {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K] (κ : K →* WithConv (A →ₐ[ℂ] ℂ))
    (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a)
    (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hp : ∀ k, Γ.coordinate.point (κ k) = κ k)
    {g₀ : Type} [AddCommGroup g₀] [Module ℝ g₀] (i : g₀ →ₗ[ℝ] g)
    (hi : ∀ Y, Γ.lie (i Y) = i Y)
    (hspan : (q).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (t : TraceCoordinates P (q))
    (hsurj : Function.Surjective (π₀))
    (hl : ∀ Y, LinearMap.trace ℂ l (LieAlgebra.ad ℂ l Y) = 0)
    (hq : ∀ U ∈ q, Γ.lie U ∈ q) (hχ : ∀ U, χ.differential U = 0)
    (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ)
    (hskew : ∀ (U V : q), Γ.lie U.val = V.val → ∀ x y,
      b (Z.action (π₀ V) x) y + b x (Z.action (π₀ U) y) = 0)
    (hs : b.IsSymm) (hb : ∀ v ≠ 0, 0 < (b v v).re) :
    N.HasPositiveEvaluationForm hP Z κ i χ := by
  obtain ⟨Λ, H, hpos, he, hk, hL⟩ :=
    exists_evaluation_integral_of_trace ((N.parameterFunctor χ hP).obj Z) Γ κ hc hsep hp (ev) b hs hb
      (N.parameterEvaluation_separating_compact_translates hP Z hspan κ hsep χ)
      (q) t (N.zero_parameter_evaluation_trace Γ hP χ Z hsurj hl hq hχ b hskew)
  refine ⟨b, Λ, H, hpos, he, hk, ?_⟩
  intro Y x y
  have h := hL (i Y) x y
  rw [hi] at h
  exact h

end ClassicalFPP.OrdinaryInduction.NormalizedData
