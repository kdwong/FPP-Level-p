import AlgebraicFPP.SpinChamberOperators
import AlgebraicFPP.SpinCircleRaising

/-! Restriction of the normalized rank-one operators to spin multiplicities. -/

noncomputable section
open Module Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
  ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.SignedOrder
open Axes CircleBlock
variable {c d : ℕ} {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  {U : SpinPlanes (c+d) c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)}
  {τ : CompactType A}
  {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- A weight-two line for one of the oriented simultaneous circles. -/
def WeightTwo (U : SpinPlanes (c+d) c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
    (τ : CompactType A) : Prop :=
  ∃ p q, ∃ v : Fin τ.dim → ℂ, v ≠ 0 ∧ angularGenerator U τ.action p q v = (2 : ℂ) • v

/-- A separating family of coefficients, on which the operator is the
identity or has the reflected weight-two multiplier. -/
def CircleCoefficients (P : Prop) (r : ℝ) (T : M →ₗ[ℂ] N) : Prop :=
  ∀ m, m ≠ 0 → ∃ (f : Dual ℂ M) (g : Dual ℂ N), f m ≠ 0 ∧
    ((∀ y, g (T y) = f y) ∨ (P ∧ ∀ y, g (T y) = ratio r * f y))

theorem WeightTwo.upper_branch (h : WeightTwo U τ) : ExchangeCircle U τ upper := by
  obtain ⟨p,q,v,hv,he⟩ := h
  refine .inr ⟨p,q,0,v,hv,by omega,?_,fun _ ↦ ⟨comparison⟩⟩
  simpa using he

theorem CircleCoefficients.factors {P : Prop} {r : ℝ} {T : M →ₗ[ℂ] N}
    (h : CircleCoefficients P r T) {Φ : Branches}
    (hb : Φ (bottom 0) r) (hu : P → 0 ≤ r ∧ Φ upper r) : Factors Φ T := by
  refine .step fun m hm ↦ ?_
  obtain ⟨f,g,hf,hg⟩ := h m hm
  rcases hg with h₁ | ⟨hp,h₂⟩
  · refine ⟨bottom 0,r,f,g,hb,hf,fun y ↦ ?_⟩
    exact (congrArg (fun z : ℂ ↦ (bottom 0).Value r (f y) z) (h₁ y)).mpr (bottom_value 0 r (f y))
  · obtain ⟨hr,he⟩ := hu hp
    refine ⟨upper,r,f,g,he,hf,fun y ↦ ?_⟩
    exact (congrArg (fun z : ℂ ↦ upper.Value r (f y) z) (h₂ y)).mpr (upper_value hr (f y))

end ClassicalFPP.SectionSeven.SignedOrder
