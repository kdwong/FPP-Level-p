import AlgebraicFPP.ExponentialFixed

/-! Commutation in the convolution algebra under exponentiation. -/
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

open scoped RingTheory.LinearMap
variable {A : Type} [CommRing A] [HopfAlgebra ℂ A]
local notation "T" => WithConv (A →ₗ[ℂ] ℂ)
local notation "P₀" => WithConv (A →ₐ[ℂ] ℂ)

/-- Evaluation of a point as an element of the convolution algebra. -/
def evaluate : (P₀) →* (T) where
  toFun p := toConv p.ofConv.toLinearMap
  map_one' := AlgHom.toLinearMap_convOne
  map_mul' _ _ := AlgHom.toLinearMap_convMul _ _

theorem evaluate_injective : Function.Injective (evaluate (A := A)) := by
  intro x y h
  exact WithConv.ext (AlgHom.ext fun a ↦ congrArg (fun z : T ↦ z.ofConv a) h)

/-- The difference between the two translations by a linear functional. -/
def difference (z : T) (a : A) : A :=
  LinearMap.tensorComponent z.ofConv (Coalgebra.comul a) -
    LinearMap.tensorComponent z.ofConv (TensorProduct.comm ℂ A A (Coalgebra.comul a))

theorem conv_commute_iff (f z : T) : Commute f z ↔ ∀ a, f.ofConv (difference z a) = 0 := by
  have he (a : A) : f.ofConv (difference z a) = (f * z).ofConv a - (z * f).ofConv a := by
    unfold difference
    rw [map_sub,LinearMap.convMul_apply,LinearMap.convMul_apply]
    generalize Coalgebra.comul (R := ℂ) a = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add]
      rw [add_sub_add_comm,hx,hy,add_sub_add_comm]
    | tmul a b => simp [LinearMap.tensorComponent_tmul,mul_comm]
  constructor
  · intro h a
    rw [he,h.eq,sub_self]
  intro h
  apply WithConv.ext
  apply LinearMap.ext
  intro a
  exact sub_eq_zero.mp ((he a).symm.trans (h a))

theorem Exponential.commutes {D : AlgebraicGroupLieAlgebra ℂ A} {t : ℝ}
    {p : A →ₐ[ℂ] ℂ} (h : Exponential D t p) {z : T}
    (hd : Commute (toConv (tangentFunctional A D)) z) : Commute (evaluate (toConv p)) z := by
  apply (conv_commute_iff _ _).mpr
  intro a
  have hs := h (difference z a)
  have he (n : ℕ) := (conv_commute_iff _ _).mp (hd.pow_left n) a
  simp only [he,mul_zero] at hs
  exact hs.unique hasSum_zero

end ClassicalFPP.CompactFactor
