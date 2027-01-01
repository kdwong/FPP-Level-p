import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagSeparation

/-! Separation of individual compact coefficients on adjacent rank-one factors. -/
noncomputable section
open Module Representation
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 580000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSix.IntegralDatum

variable {R : IntegralDatum} {K U : Type} [Group K] [AddCommGroup U] [Module ℂ U]
  {α : Representation ℂ K R.LargeSpace} {ρ : Representation ℂ K R.SmallSpace}
  {τ : Representation ℂ K U}

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {σ : Representation ℂ K X}
local notation "Ix" => Fin R.blockNumber ⊕ Fin R.blockNumber
local notation "b" => R.slot

variable {E ι : Type} [AddCommGroup E] [Module ℂ E]

/-- Restriction to one wall at a compact translate. The entry of the
inducing tensor is read by a linear form on the rank-one module. -/
structure WallEvaluations (w : Basis ι ℂ E) (ev : X →ₗ[ℂ] E) (α : Representation ℂ K R.LargeSpace)
    (ρ : Representation ℂ K R.SmallSpace) (σ : Representation ℂ K X)
    (T : X →ₗ[ℂ] Y) (β : (Fin R.blockNumber → ℝ) → ℝ) (u : ℝ) : Prop where
  lines : ∀ i j : Fin R.f, i ≠ j → ∀ s : Bool,
    (∀ z : Fin R.blockNumber → ℝ, (if s then z (b (.inl i)) + z (b (.inl j)) else z (b (.inl i)) - z (b (.inl j))) = β z) →
    ∀ k t, ∃ (B : TwoLines (R := R) α ρ σ T u) (l : Dual ℂ (ℤ →₀ ℂ)), ∀ x,
      l (B.source x) = w.repr (ev (σ k x)) t
  plane : ∀ i a, ∀ s : Bool,
    (∀ z : Fin R.blockNumber → ℝ, (if s then z (b (.inl i)) + z (b (.inr a)) else z (b (.inl i)) - z (b (.inr a))) = β z) →
    ∀ k t, ∃ (B : ThreeAxes (R := R) α ρ σ T a u) (l : Dual ℂ (SectionFour.RealPlane.SignedDiscrete.space B.parity (R.l a) (R.degrees a).1)), ∀ x,
      l (B.source x) = w.repr (ev (σ k x)) t
  sphere : 0 < R.d → ∀ i, (∀ z : Fin R.blockNumber → ℝ, z (b (.inl i)) = β z) →
    ∀ k t, ∃ (B : SphericalEnd (R := R) α ρ σ T u) (l : Dual ℂ B.V), ∀ x,
      l (B.source x) = w.repr (ev (σ k x)) t


theorem WallEvaluations.restrictions {w : Basis ι ℂ E} {ev : X →ₗ[ℂ] E}
    {T : X →ₗ[ℂ] Y} {β : (Fin R.blockNumber → ℝ) → ℝ} {u : ℝ}
    (H : WallEvaluations (R := R) w ev α ρ σ T β u)
    (h : ∀ x, (∀ k, ev (σ k x) = 0) → x = 0) :
    Restrictions (R := R) α ρ σ T β u := by
  have at_entry (x : X) (hx : x ≠ 0) : ∃ k t, w.repr (ev (σ k x)) t ≠ 0 := by
    by_contra! hm
    apply hx
    apply h
    intro k
    apply w.repr.injective
    rw [map_zero]
    exact Finsupp.ext (hm k)
  constructor
  · intro i j hij e hβ x hx
    obtain ⟨k,t,ht⟩ := at_entry x hx
    obtain ⟨B,l,hB⟩ := H.lines i j hij e hβ k t
    exact ⟨B,fun hz ↦ ht ((hB x).symm.trans ((congrArg l hz).trans (map_zero l)))⟩
  · intro i a e hβ x hx
    obtain ⟨k,t,ht⟩ := at_entry x hx
    obtain ⟨B,l,hB⟩ := H.plane i a e hβ k t
    exact ⟨B,fun hz ↦ ht ((hB x).symm.trans ((congrArg l hz).trans (map_zero l)))⟩
  intro hd i hβ x hx
  obtain ⟨k,t,ht⟩ := at_entry x hx
  obtain ⟨B,l,hB⟩ := H.sphere hd i hβ k t
  exact ⟨B,fun hz ↦ ht ((hB x).symm.trans ((congrArg l hz).trans (map_zero l)))⟩

#print axioms WallEvaluations.restrictions
end ClassicalFPP.SectionSix.IntegralDatum
