import AlgebraicFPP.CompactLineCharacter
import ClassicalFPP.ConnectedLieSubspaces

/-! A tangent eigenline on a connected algebraic group gives a rational character with the prescribed differential. -/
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

open TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B
variable (hp : AlgebraicPointsSeparate B)

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hc : ∀ x : B, x * x = x → x = 0 ∨ x = 1)

include hp hc in
theorem character_of_eigenvector {V : Type} [AddCommGroup V] [Module ℂ V]
    [TauCeti.Comodule ℂ B V] (v : V) (hv : v ≠ 0)
    (χ : 𝔨 → ℂ) (hχ : ∀ D, lieAction (B := B) V D v = χ D • v) :
    ∃ z : GroupLike ℂ B, ∀ D, tangentFunctional B D (z : B) = χ D := by
  let S := Submodule.span ℂ ({v} : Set V)
  have he (D : 𝔨) (w : V) (hw : w ∈ S) : lieAction (B := B) V D w = χ D • w := by
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul,hχ,smul_comm]
  let N := lieStableSubcomoduleOfConnected hp hc S
    (fun D w hw ↦ by rw [he D w hw]; exact S.smul_mem _ hw)
  letI : TauCeti.Comodule ℂ B S := N.instComodule
  let b : S ≃ₗ[ℂ] ℂ := (LinearEquiv.toSpanNonzeroSingleton ℂ V v hv).symm
  obtain ⟨z,_,hz⟩ := ABPTV.exists_compact_line_character hp N.instComodule b
  refine ⟨z,fun D ↦ (hz D).trans ?_⟩
  have hd (x : S) : lieAction (B := B) S D x = χ D • x := by
    apply Subtype.ext
    exact (differential_natural D N.subtype x).symm.trans (he D x x.property)
  change b (lieAction (B := B) S D (b.symm 1)) = χ D
  rw [hd,map_smul,b.apply_symm_apply,smul_eq_mul,mul_one]

end ClassicalFPP.CompactFactor
