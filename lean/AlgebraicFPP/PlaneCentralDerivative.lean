import SharedGK.Modules.Basic
import AlgebraicFPP.InvariantDifferentialTranslation
import ClassicalFPP.RationalTangentJordan
import ClassicalFPP.RationalPointSeparation

/-! A conjugation-invariant regular function defines an invariant
functional on the enveloping algebra by evaluation at the identity. -/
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


def operator : U →ₐ[ℂ] End ℂ A := UniversalEnvelopingAlgebra.lift ℂ (lieAction (B := A) A)

theorem operator_ι (X : 𝔤) : operator (i₀ X) = X.val.toLinearMap := by
  rw [operator,UniversalEnvelopingAlgebra.lift_ι_apply,regular_lieAction_eq_derivation]

def jet (a : A) : Dual ℂ (U) :=
  (ε).comp ((LinearMap.applyₗ (R := ℂ) (M₂ := A) a).comp operator.toLinearMap)

theorem jet_apply (a : A) (u : U) : jet a u = ε (operator u a) := rfl

theorem comul_operator (u : U) (a : A) :
    Δ (operator u a) = (operator u).lTensor A (Δ a) := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing a with
  | «ι» X =>
    rw [operator_ι]
    exact X.property a
  | algebraMap c =>
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,End.one_apply,map_smul]
    generalize Δ a = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add,smul_add,ha,hb]
    | tmul a b => rw [LinearMap.lTensor_tmul,LinearMap.smul_apply,End.one_apply,TensorProduct.tmul_smul]
  | add x y hx hy =>
    rw [map_add,LinearMap.add_apply,map_add,hx,hy,LinearMap.lTensor_add,LinearMap.add_apply]
  | mul x y hx hy =>
    rw [map_mul,End.mul_apply,hx,hy]
    generalize Δ a = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul a b => simp only [LinearMap.lTensor_tmul,End.mul_apply]

theorem operator_component (u : U) (a : A) :
    operator u a = LinearMap.tensorComponent ((ε).comp (operator u)) (Δ a) := by
  have he : LinearMap.tensorComponent ε (Δ (operator u a)) = operator u a := by
    change atPoint (1 : WithConv (A →ₐ[ℂ] ℂ)).ofConv (reg) (operator u a) = _
    change pointRepresentation (reg) 1 _ = _
    rw [map_one,End.one_apply]
  rw [comul_operator] at he
  refine he.symm.trans ?_
  generalize Δ a = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a b => rw [LinearMap.lTensor_tmul,LinearMap.tensorComponent_tmul,
      LinearMap.tensorComponent_tmul,LinearMap.comp_apply]

#print axioms operator_component
end ClassicalFPP.ABPTV.InvariantDifferentials
