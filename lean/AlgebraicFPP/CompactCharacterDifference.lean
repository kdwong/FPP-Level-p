import AlgebraicFPP.CompactScalarComparison
import AlgebraicFPP.TranslatedDifferential

/-! Integration of the scalar difference of two compact highest weights. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
namespace CompactWeightData
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} (D : CompactWeightData P)
  (hD : D.HasKillingNorm)

local notation "A₁" => ℂ ⊗[ℝ] A
local notation "𝔫" => positiveRootSubalgebra D.h D.positiveElement

open CompactFactor

variable (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
  {δ τ : CompactType A} {μ ν : Module.Dual ℂ D.h}

include hD hA hK in
/-- If two compact highest weights differ by the restriction of a
scalar Lie character, the character integrates on the given group. -/
theorem character_of_highest_difference
    (hδ : D.IsHighestWeight δ μ) (hτ : D.IsHighestWeight τ ν)
    (ℓ : AlgebraicGroupLieAlgebra ℂ (A₁) →ₗ⁅ℂ⁆ ℂ)
    (hℓ : ∀ H : D.h, μ H + ℓ (P.compactTangentEquiv H.val) = ν H) :
    ∃ η : GroupLike ℂ (A₁), ∀ Z, tangentFunctional (A₁) Z (η : A₁) = ℓ Z := by
  letI := δ.action
  letI := τ.action
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (A₁)) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  let j := P.compactTangentEquiv.toLieHom
  let U := Fin δ.dim → ℂ
  let V := Fin τ.dim → ℂ
  let ρ := (shiftedAction (lieAction (B := A₁) U) ℓ).comp j
  let π := (lieAction (B := A₁) V).comp j
  have hρ := shifted_simple hA hK δ.simple j P.compactTangentEquiv.surjective ℓ
  have hπ := shifted_simple hA hK τ.simple j P.compactTangentEquiv.surjective 0
  rw [shiftedAction_zero] at hπ
  obtain ⟨v,hv,hvc,hvp⟩ := hδ
  have hs : ∃ u, u ≠ 0 ∧ (∀ T : D.h, ρ T.val u = ν T • u) ∧ ∀ Y : 𝔫, ρ Y.val u = 0 := by
    refine ⟨v,hv,?_,?_⟩
    · intro H
      have hh : lieAction (B := A₁) U (j H.val) v = μ H • v := hvc H
      change lieAction (B := A₁) U (j H.val) v + ℓ (j H.val) • v = _
      rw [hh,← add_smul,show μ H + ℓ (j H.val) = ν H from hℓ H]
    intro Y
    have hh : lieAction (B := A₁) U (j Y.val) v = 0 := hvp Y
    have hz : ℓ (j Y.val) = 0 := D.compact_character_positive hD (ℓ.comp j) Y
    change lieAction (B := A₁) U (j Y.val) v + ℓ (j Y.val) • v = _
    rw [hh,hz,zero_smul,zero_add]
  obtain ⟨e,he⟩ := D.compact_equiv_of_highest hD ρ π hρ hπ ν hs hτ
  refine character_of_intertwiner hA hK e.toLinearMap ⟨v,fun h ↦ hv (e.injective
    (h.trans e.map_zero.symm))⟩ ℓ ?_
  intro Z u
  obtain ⟨X,rfl⟩ := P.compactTangentEquiv.surjective Z
  have h : e (lieAction (B := A₁) U (j X) u + ℓ (j X) • u) =
      lieAction (B := A₁) V (j X) (e u) := he X u
  rw [map_add,map_smul] at h
  exact sub_eq_of_eq_add' h.symm

end CompactWeightData

end ClassicalFPP
