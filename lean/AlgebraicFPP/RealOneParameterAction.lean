import AlgebraicFPP.FiniteOneParameter
import AlgebraicFPP.ExponentialFixed
import AlgebraicFPP.RealSubgroupExponential
import AlgebraicFPP.VariationProduct
import ClassicalFPP.ComplexPointHom

/-! The exponential of a real tangent vector on a rational compact
representation, including the contragredient representation. -/

noncomputable section
open Module Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule Variation TauCeti.Comodule
open scoped RingTheory.LinearMap

variable {A V : Type} [CommRing A] [HopfAlgebra ℝ A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V)
  {D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)}
  {Z : AlgebraicGroupLieAlgebra ℝ A}
local notation "B" => ℂ ⊗[ℝ] A


def realOrbit (Z : AlgebraicGroupLieAlgebra ℝ A) (t : ℝ) : End ℂ V :=
  pointRepresentation c (complexPointHom A (exponentialPoint Z t))

def infinitesimal (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) : End ℂ V :=
  letI := c
  lieAction V D

theorem realOrbit_zero (Z : AlgebraicGroupLieAlgebra ℝ A) : realOrbit c Z 0 = 1 := by
  rw [realOrbit,exponentialPoint_zero,map_one,map_one]

theorem RealLift.realOrbit_derivative (h : RealLift D Z) (v : V) :
    Derivative (fun t ↦ realOrbit c Z t v) (infinitesimal c D v) :=
  atPoint_derivative c (fun t ↦ complexPoint A (exponentialPoint Z t).ofConv) D h.derivative v

theorem RealLift.realOrbit_add (h : RealLift D Z) (t u : ℝ) :
    realOrbit c Z (t+u) = realOrbit c Z t * realOrbit c Z u := by
  letI := c
  let T := toConv (tangentFunctional (B) D)
  let R := CompactHecke.comoduleAction (C := B) V
  refine DerivationSeries.linear_group_of_series (R T) _ ?_ t u
  intro s v l
  let a := matrixCoefficient (C := B) l v
  have he (n : ℕ) : (T ^ n).ofConv a = l ((R T ^ n) v) := by
    rw [← map_pow]
    exact coefficient_component c _ l v
  have ha : complexPoint A (exponentialPoint Z s).ofConv a = l (realOrbit c Z s v) :=
    coefficient_component c (complexPoint A (exponentialPoint Z s).ofConv).toLinearMap l v
  have hs : HasSum (fun n : ℕ ↦ ((s ^ n / n.factorial : ℝ) : ℂ) *
      (T ^ n).ofConv a) (complexPoint A (exponentialPoint Z s).ofConv a) := h.expansion s a
  simpa only [he,ha] using hs

def dualOrbit (Z : AlgebraicGroupLieAlgebra ℝ A) (t : ℝ) : End ℂ (Dual ℂ V) :=
  (realOrbit c Z (-t)).dualMap

theorem dualOrbit_zero (Z : AlgebraicGroupLieAlgebra ℝ A) : dualOrbit c Z 0 = 1 := by
  rw [dualOrbit,neg_zero,realOrbit_zero]
  rfl

theorem RealLift.dualOrbit_add (h : RealLift D Z) (t u : ℝ) :
    dualOrbit c Z (t+u) = dualOrbit c Z t * dualOrbit c Z u := by
  unfold dualOrbit
  rw [neg_add_rev,h.realOrbit_add c]
  rfl

theorem RealLift.dualOrbit_derivative (h : RealLift D Z) (l : Dual ℂ V) :
    Derivative (fun t ↦ dualOrbit c Z t l) ((-(infinitesimal c D).dualMap) l) := by
  intro z
  obtain ⟨v,rfl⟩ := (Module.evalEquiv ℂ V).surjective z
  change HasDerivAt (fun t ↦ l (realOrbit c Z (-t) v)) (-(l (infinitesimal c D v))) 0
  rw [← map_neg]
  exact (h.realOrbit_derivative c v).reverse l

theorem RealLift.dualOrbit_eq (h : RealLift D Z) (t : ℝ) :
    dualOrbit c Z t = (pointRepresentation c).dual (complexPointHom A (exponentialPoint Z t)) := by
  let k := complexPointHom A (exponentialPoint Z t)
  have he : realOrbit c Z (-t) = pointRepresentation c k⁻¹ := by
    have h₁ : pointRepresentation c k * realOrbit c Z (-t) = 1 :=
      (h.realOrbit_add c t (-t)).symm.trans (by rw [add_neg_cancel,realOrbit_zero])
    have h₂ : pointRepresentation c k⁻¹ * pointRepresentation c k = 1 := by
      rw [← map_mul,inv_mul_cancel,map_one]
    exact left_inv_eq_right_inv h₂ h₁ |>.symm
  rw [dualOrbit,he]
  rfl

end ClassicalFPP.CompactFactor
