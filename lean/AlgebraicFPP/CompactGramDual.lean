import AlgebraicFPP.CompactPair
import ClassicalFPP.CartanHermitianCore
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Killing duality on a compact Cartan subalgebra defined over the reals. -/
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

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
open scoped ComplexConjugate
open LieModule
variable {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  (h : LieSubalgebra ℂ P.k)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (𝔤)
local notation "σ" => complexificationConjugation g
local notation "W" => Module.Dual ℂ h

variable (hr : ∀ x : h, ∃ y : h, y.val.val = complexificationConjugation g x.val.val)

/-- The duality map defined by the Killing form of the ambient algebra. -/
def gram : h →ₗ[ℂ] (W) :=
  let i := P.k.incl.toLinearMap.comp h.incl.toLinearMap
  (κ).comp i i

theorem gram_eq (x y : h) : gram h x y = κ x.val.val y.val.val := rfl

theorem gram_symm (x y : h) : gram h x y = gram h y x :=
  traceForm_comm ℂ (𝔤) (𝔤) x.val.val y.val.val

include hr in
theorem gram_injective : Function.Injective (gram h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hne
  have hpos := P.cartanHermitianForm_positive x.val.val
    (fun e ↦ hne (Subtype.ext (Subtype.ext e)))
  obtain ⟨y,hy⟩ := hr x
  rw [P.cartanHermitianForm_compact,← hy,← gram_eq,gram_symm,hx,
    LinearMap.zero_apply,neg_zero,Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

/-- The inverse duality on any compact Cartan defined over the reals. -/
def representative : (W) ≃ₗ[ℂ] h :=
  (LinearEquiv.ofBijective (gram h) ⟨gram_injective h hr,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := gram h) (by simp)).mp (gram_injective h hr)⟩).symm

theorem gram_representative (μ : W) : gram h (representative h hr μ) = μ :=
  (representative h hr).symm_apply_apply μ

theorem representative_gram (x : h) : representative h hr (gram h x) = x :=
  (representative h hr).apply_symm_apply x

theorem representative_eq (μ : W) (T : h) :
    μ T = κ (representative h hr μ).val.val T.val.val :=
  (LinearMap.congr_fun (gram_representative h hr μ) T).symm

end ClassicalFPP.CompactFactor
