import AlgebraicFPP.RealPartLie
import AlgebraicFPP.CartanFormRestriction

/-! The Cartan involution of a real summand. -/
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

open scoped ComplexConjugate
variable {g : Type} [LieRing g] [LieAlgebra ℝ g]
  (S : LieSubalgebra ℂ (ℂ ⊗[ℝ] g))
local notation "σ" => complexificationConjugation g
local notation "𝔤" => ℂ ⊗[ℝ] g

variable [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  (θ : g ≃ₗ⁅ℝ⁆ g) (ht : IsCartanInvolution θ)
  (hS : ∀ x ∈ S, complexificationLieEquiv θ x ∈ S)

/-- Real restriction of an involution preserving the summand. -/
def realTheta : realPart S ≃ₗ⁅ℝ⁆ realPart S := by
  have hm (x : realPart S) : θ x.val ∈ realPart S :=
    hS ((1:ℂ) ⊗ₜ[ℝ] x.val) x.property
  let f : realPart S →ₗ⁅ℝ⁆ realPart S :=
    { toFun := fun x ↦ ⟨θ x.val,hm x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add θ x.val y.val)
      map_smul' := fun a x ↦ Subtype.ext (map_smul θ a x.val)
      map_lie' := fun {x y} ↦ Subtype.ext (θ.map_lie x.val y.val) }
  have he : Function.Involutive f := fun x ↦ Subtype.ext (ht.1 x.val)
  exact LieEquiv.ofBijective f he.bijective

local notation "θ₀" => realTheta S θ ht hS
local notation "f" => complexificationLieHom (LieSubalgebra.incl (realPart S))

theorem realTheta_val (x : realPart S) : ((θ₀) x).val = θ x.val := rfl

theorem realTheta_complex (x : ℂ ⊗[ℝ] realPart S) :
    (f) (complexificationLieEquiv (θ₀) x) = complexificationLieEquiv θ ((f) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul z y => rw [complexificationLieEquiv_tmul,realPart_tmul,realPart_tmul,
      complexificationLieEquiv_tmul,realTheta_val]
  | add y z hy hz => simp only [map_add,hy,hz]

variable (hc : ∀ x : realPart S, (∀ y : realPart S, ⁅x,y⁆ = 0) → x = 0)

include ht hS hc in
theorem realPart_killing : IsKilling ℝ (realPart S) :=
  killing_restriction (θ₀) θ ht (realPart S).incl Subtype.val_injective (fun _ ↦ rfl) hc

include hc in
theorem realTheta_isCartan [IsSemisimple ℝ (realPart S)] : IsCartanInvolution (θ₀) :=
  ⟨fun x ↦ Subtype.ext (ht.1 x.val),
    positive_restriction (θ₀) θ ht (realPart S).incl Subtype.val_injective (fun _ ↦ rfl) hc⟩

end ClassicalFPP.CompactFactor
