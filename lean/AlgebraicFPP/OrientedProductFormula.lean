import SharedGK.Modules.Basic
import ClassicalFPP.SectionSixLongOperator
import AlgebraicFPP.CompactOperatorImage

noncomputable section
open Module Representation
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix.IntegralDatum
local notation "Ray" => Set.Ici (0 : ℝ)
variable {K T V W : Type} [Group K] [AddCommGroup T] [Module ℂ T]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {J : Ray → Type} [∀ t, AddCommGroup (J t)] [∀ t, Module ℂ (J t)]

/-- Factorization on compact multiplicities for a specified family of
operators. It makes no reference to a choice of irreducible constituents. -/
structure OrderedColumnFactors (R : IntegralDatum) (I : Finset (Fin R.f))
    (α : Representation ℂ K R.LargeSpace) (β : Representation ℂ K R.SmallSpace)
    (τ : Representation ℂ K T) (ρ : Representation ℂ K V)
    (ω : Representation ℂ K W) (long : Ray → ρ.IntertwiningMap ω) where
  m : ℕ
  n : ℕ
  p : ℕ
  source : Ray → (τ.IntertwiningMap ρ) ≃ₗ[ℂ] (Fin m → ℂ)
  target : Ray → (τ.IntertwiningMap ω) ≃ₗ[ℂ] (Fin p → ℂ)
  internal : Ray → (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)
  external : Ray → (Fin n → ℂ) →ₗ[ℂ] (Fin p → ℂ)
  integral : R.CentralIntegral I internal
  factors : ∀ t, R.MovingFactors I α β τ t.val (external t)
  decomposition : ∀ t, (target t).toLinearMap.comp (IntertwiningMap.llcomp τ ρ ω (long t)) =
    (external t).comp ((internal t).comp (source t).toLinearMap)

/-- The factorization computes the compact action on every module
identified with the image of the given operator. -/
def OrderedColumnFactors.toLong {R : IntegralDatum} {I : Finset (Fin R.f)}
    {α : Representation ℂ K R.LargeSpace} {β : Representation ℂ K R.SmallSpace}
    {τ : Representation ℂ K T} {ρ : Representation ℂ K V} {ω : Representation ℂ K W}
    {long : Ray → ρ.IntertwiningMap ω}
    (L : R.OrderedColumnFactors I α β τ ρ ω long)
    (η : ∀ t, Representation ℂ K (J t))
    (e : ∀ t, (long t).range.toRepresentation.Equiv (η t)) :
    R.LongOperator I α β τ ρ ω η :=
  ⟨long, e, L.m, L.n, L.p, L.source, L.target, L.internal, L.external,
    L.integral, L.factors, L.decomposition⟩

end ClassicalFPP.SectionSix.IntegralDatum
