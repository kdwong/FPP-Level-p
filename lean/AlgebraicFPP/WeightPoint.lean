import AlgebraicFPP.WeightTangent
import Mathlib.Analysis.SpecialFunctions.Exp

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

theorem weight_span : (⨆ a : ℂ, E a) = ⊤ := by
  have h := iSup_tangentGenEigenspaces_eq_top (V := A) D
  rw [regular_lieAction_eq_derivation D] at h
  exact h

theorem regular_induction {p : A → Prop} (mem : ∀ a : ℂ, ∀ x ∈ E a, p x)
    (zero : p 0) (add : ∀ x y, p x → p y → p (x+y)) (x : A) : p x := by
  have hx : x ∈ ⨆ a : ℂ, E a := (weight_span D).symm ▸ Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem a y hy => exact mem a y hy
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy

private def degreeDecomposition : DirectSum.Decomposition (E) :=
  (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (Module.End.independent_maxGenEigenspace (T)) (weight_span D)).chooseDecomposition

variable (t : ℝ)

/-- On the generalized eigenspace of weight z the semisimple one-parameter
group acts by the scalar exp(t z). -/
def degreeAction : End ℂ A := by
  letI := degreeDecomposition D
  exact (DirectSum.toModule ℂ ℂ A (fun z ↦ Complex.exp (t*z) • (E z).subtype)).comp
    (DirectSum.decomposeLinearEquiv (E)).toLinearMap

theorem degreeAction_apply (z : ℂ) {v : A} (hv : v ∈ E z) :
    degreeAction D t v = Complex.exp (t*z) • v := by
  letI := degreeDecomposition D
  let w : E z := ⟨v, hv⟩
  change (DirectSum.toModule ℂ ℂ A (fun a ↦ Complex.exp (t*a) • (E a).subtype))
    (DirectSum.decomposeLinearEquiv (E) (w : A)) = Complex.exp (t*z) • v
  rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe]
  change (DirectSum.toModule ℂ ℂ A (fun a ↦ Complex.exp (t*a) • (E a).subtype))
    (DirectSum.lof ℂ ℂ (E) z w) = Complex.exp (t*z) • v
  simp only [DirectSum.toModule_lof,LinearMap.smul_apply,Submodule.subtype_apply] <;> rfl

theorem degreeAction_mul (x y : A) :
    degreeAction D t (x*y) = degreeAction D t x * degreeAction D t y := by
  induction x using regular_induction D with
  | zero => simp
  | add x z hx hz => simp only [add_mul,map_add,hx,hz]
  | mem a x hx =>
    induction y using regular_induction D with
    | zero => simp
    | add y z hy hz => simp only [mul_add,map_add,hy,hz]
    | mem b y hy =>
      rw [degreeAction_apply D t (a+b) (product_mem_tangentGenEigenspace D.val _ _ hx hy),
        degreeAction_apply D t a hx,degreeAction_apply D t b hy,
        mul_add,Complex.exp_add,mul_smul,smul_mul_assoc,mul_smul_comm]

end ClassicalFPP.WeightLattice
