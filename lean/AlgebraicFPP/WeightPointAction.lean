import AlgebraicFPP.WeightPoint
import ClassicalFPP.RegularHomTranslation

noncomputable section
open Module Langlands.LinearAlgebraicGroups TauCeti.Comodule
open scoped Classical TensorProduct DirectSum ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.WeightLattice
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  (D : AlgebraicGroupLieAlgebra ℂ A)
local notation "T" => D.val.toLinearMap
local notation "E" => fun a : ℂ ↦ Module.End.maxGenEigenspace D.val.toLinearMap a

open WithConv
variable (t : ℝ)

theorem degreeAction_one : degreeAction D t 1 = 1 := by
  have h : (1 : A) ∈ E 0 := by
    apply Module.End.eigenspace_le_maxGenEigenspace
    rw [Module.End.mem_eigenspace_iff]
    change D.val 1 = _
    simp
  rw [degreeAction_apply D t 0 h,mul_zero,Complex.exp_zero,one_smul]

/-- The point obtained by exponentiating the semisimple part of a
left-invariant vector field. -/
def degreePoint : WithConv (A →ₐ[ℂ] ℂ) :=
  toConv ((Bialgebra.counitAlgHom ℂ A).comp
    (AlgHom.ofLinearMap (degreeAction D t) (degreeAction_one D t) (degreeAction_mul D t)))

theorem degreePoint_apply (a : A) :
    (degreePoint D t).ofConv a = Coalgebra.counit (R := ℂ) (degreeAction D t a) := rfl

/-- This point acts with the prescribed scalar on every weight of every
rational representation, including generalized weights. -/
theorem degreePoint_weight {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ A V) (z : ℂ) {v : V}
    (hv : letI := c; v ∈ (lieAction V D).maxGenEigenspace z) :
    atPoint (degreePoint D t).ofConv c v = Complex.exp (t*z) • v := by
  letI := c
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro φ
  let f := matrixCoefficientHom (B := A) φ
  have h (u : V) : f (lieAction V D u) = (T) (f u) :=
    (differential_natural D f u).symm.trans
      (LinearMap.congr_fun (regular_lieAction_eq_derivation D) _)
  have hm := map_maxGenEigenspace_of_intertwining (f := lieAction V D) (g := T)
    f.toLinearMap h z hv
  rw [map_sub, ← matrixCoefficient_atPoint c, degreePoint_apply]
  change Coalgebra.counit (R := ℂ) (degreeAction D t (f.toLinearMap v)) -
    φ (Complex.exp (t*z) • v) = 0
  rw [degreeAction_apply D t z hm,map_smul,map_smul]
  exact sub_eq_zero.mpr (congrArg (Complex.exp (t*z) • ·) (counit_matrixCoefficient φ v))

end ClassicalFPP.WeightLattice
