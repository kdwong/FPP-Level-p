import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCentralDerivative
import ClassicalFPP.RegularHomTranslation

/-! Cyclic invariance of all derivatives of a class function. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 490000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.InvariantDifferentials
open RationalComodule TauCeti.Comodule WithConv CompactFactor SectionTen
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type} [CommRing A] [HopfAlgebra ℂ A]
local notation "𝔤" => AlgebraicGroupLieAlgebra ℂ A
local notation "U" => UniversalEnvelopingAlgebra ℂ (𝔤)
local notation "i₀" => UniversalEnvelopingAlgebra.ι ℂ
local notation "ε" => (Coalgebra.counit : A →ₗ[ℂ] ℂ)
local notation "Δ" => (Coalgebra.comul : A →ₗ[ℂ] A ⊗[ℂ] A)
local notation "sw" => TensorProduct.comm ℂ A A
local notation "reg" => (inferInstance : TauCeti.Comodule ℂ A A)


def Central (a : A) := ∀ p q : WithConv (A →ₐ[ℂ] ℂ), (p*q).ofConv a = (q*p).ofConv a

theorem Central.symmetric {a : A} (h : Central a) (hs : AlgebraicPointsSeparate A) :
    sw (Δ a) = Δ a := by
  apply tensor_eq_of_algebraicPoints hs
  intro p
  apply hs
  intro q
  change q (leftTranslation (toConv p) a) = q (atPoint p (reg) a)
  exact (leftTranslation_eval (toConv p) (toConv q) a).trans
    ((h _ _).trans (regular_atPoint_eval (toConv p) (toConv q) a).symm)

private theorem swap_functionals (f g : Dual ℂ A) (t : A ⊗[ℂ] A) :
    f (LinearMap.tensorComponent g (sw t)) = g (LinearMap.tensorComponent f t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a b =>
    rw [TensorProduct.comm_tmul,LinearMap.tensorComponent_tmul,LinearMap.tensorComponent_tmul,
      map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

theorem Central.cyclic {a : A} (h : Central a) (hs : AlgebraicPointsSeparate A) (u v : U) :
    jet a (u * v) = jet a (v * u) := by
  have he := swap_functionals ((ε).comp (operator u)) ((ε).comp (operator v)) (Δ a)
  rw [h.symmetric hs,← operator_component,←operator_component] at he
  rw [jet_apply,jet_apply,map_mul,map_mul]
  exact he

theorem Central.invariant {a : A} (h : Central a) (hs : AlgebraicPointsSeparate A)
    (X : 𝔤) (u : U) : jet a ⁅i₀ X,u⁆ = 0 := by
  rw [Ring.lie_def,map_sub,h.cyclic hs,sub_self]

#print axioms Central.invariant
end ClassicalFPP.ABPTV.InvariantDifferentials
