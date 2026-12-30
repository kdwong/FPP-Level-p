import AlgebraicFPP.WeightPointAction
import ClassicalFPP.CoordinateTangentConjugation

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
variable (γ : CoordinateConjugation A) (hd : γ.tangent D = D)

include hd in
theorem real_degree (a : ℂ) {x : A} (hx : x ∈ E a) : γ.equiv x ∈ E (conj a) := by
  have comm (y : A) : γ.equiv ((T) y) = (T) (γ.equiv y) := by
    have h := congrArg (fun Y : AlgebraicGroupLieAlgebra ℂ A ↦ Y.val (γ.equiv y)) hd
    change γ.equiv (D.val (γ.equiv (γ.equiv y))) = D.val (γ.equiv y) at h
    rw [γ.involutive] at h
    exact h
  have step (y : A) : γ.equiv (((T) - a • 1) y) =
      ((T) - conj a • 1) (γ.equiv y) := by
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
      map_sub,map_smulₛₗ,comm]
  have power (n : ℕ) : ∀ y : A, γ.equiv ((((T) - a • 1) ^ n) y) =
      (((T) - conj a • 1) ^ n) (γ.equiv y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro y
      rw [pow_succ,pow_succ,Module.End.mul_apply,Module.End.mul_apply,ih,step]
  obtain ⟨n,hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
  exact (Module.End.mem_maxGenEigenspace _ _ _).mpr
    ⟨n,(power n x).symm.trans (by rw [hn,map_zero])⟩

include hd in
theorem degreeAction_real (t : ℝ) (x : A) :
    degreeAction D t (γ.equiv x) = γ.equiv (degreeAction D t x) := by
  induction x using regular_induction D with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | mem a x hx =>
    rw [degreeAction_apply D t (conj a) (real_degree D γ hd a hx),
      degreeAction_apply D t a hx,map_smulₛₗ,← Complex.exp_conj,map_mul,Complex.conj_ofReal]

include hd in
theorem degreePoint_real (t : ℝ) : γ.point (degreePoint D t) = degreePoint D t := by
  apply ofConv_injective
  ext x
  rw [CoordinateConjugation.point_apply,degreePoint_apply,degreePoint_apply,
    degreeAction_real D γ hd,γ.counit,starRingEnd_self_apply]

end ClassicalFPP.WeightLattice
