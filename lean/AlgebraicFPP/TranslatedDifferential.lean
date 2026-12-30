import ClassicalFPP.RationalConnectedIntertwiners
import AlgebraicFPP.ConnectedIntertwiningCharacter

/-! Scalar translation preserves irreducibility under a surjective change of Lie algebra. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

attribute [local instance 100] LieRing.ofAssociativeRing

variable {B L V : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V]
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B

/-- Adding a scalar Lie character to a differential. -/
def shiftedAction (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (ℓ : L →ₗ⁅ℂ⁆ ℂ) :
    L →ₗ⁅ℂ⁆ Module.End ℂ V where
  toLinearMap := ρ.toLinearMap + ℓ.toLinearMap.smulRight (LinearMap.id : Module.End ℂ V)
  map_lie' := by
    intro X Y
    apply LinearMap.ext
    intro v
    change ρ ⁅X,Y⁆ v + ℓ ⁅X,Y⁆ • v =
      ⁅ρ X + ℓ X • (LinearMap.id : Module.End ℂ V),
        ρ Y + ℓ Y • (LinearMap.id : Module.End ℂ V)⁆ v
    have hz : ℓ ⁅X,Y⁆ = 0 := by rw [ℓ.map_lie,Ring.lie_def,mul_comm,sub_self]
    rw [ρ.map_lie,hz,zero_smul,add_zero]
    simp only [Ring.lie_def,LinearMap.sub_apply,Module.End.mul_apply,LinearMap.add_apply,
      LinearMap.smul_apply,LinearMap.id_apply,map_add,map_smul,smul_add,
      smul_comm (ℓ Y) (ℓ X)]
    abel

theorem shiftedAction_apply (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (ℓ : L →ₗ⁅ℂ⁆ ℂ)
    (X : L) (v : V) : shiftedAction ρ ℓ X v = ρ X v + ℓ X • v := rfl

theorem shiftedAction_zero (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V) : shiftedAction ρ 0 = ρ := by
  ext X v
  rw [shiftedAction_apply]
  change ρ X v + (0 : ℂ) • v = _
  rw [zero_smul,add_zero]

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hp : AlgebraicPointsSeparate B) (hc : ∀ x : B, x*x = x → x = 0 ∨ x = 1)

include hp hc in
theorem shifted_simple [TauCeti.Comodule ℂ B V]
    (hs : Nontrivial V ∧ ∀ S : TauCeti.Subcomodule ℂ B V, S = ⊥ ∨ S = ⊤)
    (π : L →ₗ⁅ℂ⁆ 𝔨) (hπ : Function.Surjective π) (ℓ : 𝔨 →ₗ⁅ℂ⁆ ℂ) :
    let ρ := (shiftedAction (lieAction (B := B) V) ℓ).comp π
    letI := LieRingModule.compLieHom V ρ
    letI := LieModule.compLieHom V ρ
    LieModule.IsIrreducible ℂ L V := by
  letI := hs.1
  let ρ := (shiftedAction (lieAction (B := B) V) ℓ).comp π
  letI := LieRingModule.compLieHom V ρ
  letI := LieModule.compLieHom V ρ
  apply LieModule.IsIrreducible.mk
  intro S hS
  let N := lieStableSubcomoduleOfConnected hp hc S.toSubmodule (by
    intro D v hv
    obtain ⟨X,rfl⟩ := hπ D
    have h : lieAction (B := B) V (π X) v + ℓ (π X) • v ∈ S.toSubmodule :=
      S.lie_mem (x := X) hv
    exact (S.toSubmodule.add_mem_iff_left (S.toSubmodule.smul_mem (ℓ (π X)) hv)).mp h)
  rcases hs.2 N with hb | ht
  · exact (hS (LieSubmodule.toSubmodule_injective
      (TauCeti.Subcomodule.toSubmodule_eq_bot.mpr hb))).elim
  · exact LieSubmodule.toSubmodule_injective (TauCeti.Subcomodule.toSubmodule_eq_top.mpr ht)

end ClassicalFPP.CompactFactor
