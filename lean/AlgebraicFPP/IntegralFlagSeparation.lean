import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagActive
import AlgebraicFPP.IntegralFlagTwoLines
import AlgebraicFPP.IntegralFlagThreeAxes
import AlgebraicFPP.IntegralFlagSpherical
import ClassicalFPP.SectionSixRankOne

/-! Separation of compact sections by their restrictions to a single wall. -/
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

/-- Rank-one restriction in stages, before choosing a compact type or a deformation.
The local maps may depend on the translating compact point and on the
coefficient on the factors outside the wall. -/
structure Restrictions (α : Representation ℂ K R.LargeSpace)
    (ρ : Representation ℂ K R.SmallSpace) (σ : Representation ℂ K X)
    (T : X →ₗ[ℂ] Y) (β : (Fin R.blockNumber → ℝ) → ℝ) (u : ℝ) : Prop where
  lines : ∀ i j : Fin R.f, i ≠ j → ∀ s : Bool,
    (∀ z : Fin R.blockNumber → ℝ, (if s then z (b (.inl i)) + z (b (.inl j)) else z (b (.inl i)) - z (b (.inl j))) = β z) →
    ∀ x, x ≠ 0 → ∃ B : TwoLines (R := R) α ρ σ T u, B.source x ≠ 0
  plane : ∀ i a, ∀ s : Bool,
    (∀ z : Fin R.blockNumber → ℝ, (if s then z (b (.inl i)) + z (b (.inr a)) else z (b (.inl i)) - z (b (.inr a))) = β z) →
    ∀ x, x ≠ 0 → ∃ B : ThreeAxes (R := R) α ρ σ T a u, B.source x ≠ 0
  sphere : 0 < R.d → ∀ i, (∀ z : Fin R.blockNumber → ℝ, z (b (.inl i)) = β z) →
    ∀ x, x ≠ 0 → ∃ B : SphericalEnd (R := R) α ρ σ T u, B.source x ≠ 0

open SectionSeven SectionSeven.SignedOrder
theorem Restrictions.kernel [Module.Finite ℂ U] {I : Finset (Fin R.f)}
    {T : X →ₗ[ℂ] Y} (W : R.Wall I) (u : ℝ)
    (H : Restrictions (R := R) α ρ σ T (fun z ↦ W.root z) u)
    (hu : W.threshold < u)
    (h : InColumns (R := R) α ρ τ)
    (j : τ.IntertwiningMap σ) (hz : ∀ v, T (j v) = 0) : j = 0 := by
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  change j v = 0
  by_contra hn
  cases W with
  | sum i j' hi hj he =>
    obtain ⟨B,hB⟩ := H.lines i j' he true (fun _ ↦ rfl) (j v) hn
    exact hB (B.kernel hu h j v (hz v))
  | line i j' hi hj s =>
    obtain ⟨B,hB⟩ := H.lines i j' (fun e ↦ hj (e ▸ hi)) s (fun _ ↦ rfl) (j v) hn
    exact hB (B.kernel hu h j v (hz v))
  | plane i a hi s =>
    obtain ⟨B,hB⟩ := H.plane i a s (fun _ ↦ rfl) (j v) hn
    exact hB (B.kernel hu h j hz v)
  | sphere i hi hd =>
    obtain ⟨B,hB⟩ := H.sphere hd i (fun _ ↦ rfl) (j v) hn
    exact hB (B.kernel hu h j v (hz v))

#print axioms Restrictions.kernel
end ClassicalFPP.SectionSix.IntegralDatum
