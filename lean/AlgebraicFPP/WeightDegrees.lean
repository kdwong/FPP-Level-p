import ClassicalFPP.DerivationWeightProduct
import ClassicalFPP.LocallyFiniteJordanParts
import Mathlib.RingTheory.Derivation.Basic

/-! A derivation of a commutative complex algebra grades it by its
generalized eigenvalues. An additive function on the group of degrees
therefore defines another derivation. -/
noncomputable section

open Module
open scoped DirectSum
namespace ClassicalFPP.WeightLattice
set_option autoImplicit false
set_option maxHeartbeats 420000

variable {A : Type*} [CommRing A] [Algebra ℂ A] (T : Derivation ℂ A A)

variable (W : Submodule ℤ ℂ)
local notation "E" => fun a : W ↦ Module.End.maxGenEigenspace T.toLinearMap (a : ℂ)

/-- The degrees of the generalized eigenspaces belong to the indicated
additive subgroup of the complex numbers. -/
def Supported : Prop := (⨆ a : W, E a) = ⊤

variable (hs : Supported T W) (χ : W →ₗ[ℤ] ℂ)

private def decomposition (h : Supported T W) : DirectSum.Decomposition (E) := by
  classical
  exact (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((Module.End.independent_maxGenEigenspace T.toLinearMap).comp (f := fun w : W ↦ (w : ℂ))
      Subtype.val_injective) h).chooseDecomposition

/-- Scalar multiplication by the value of the additive function on each degree. -/
def diagonal (h : Supported T W) (f : W →ₗ[ℤ] ℂ) : End ℂ A := by
  classical
  letI := decomposition T W h
  exact (DirectSum.toModule ℂ W A (fun a ↦ f a • (E a).subtype)).comp
    (DirectSum.decomposeLinearEquiv (E)).toLinearMap

theorem diagonal_apply (a : W) {x : A} (hx : x ∈ E a) :
    diagonal T W hs χ x = χ a • x := by
  classical
  letI := decomposition T W hs
  let y : E a := ⟨x,hx⟩
  change (DirectSum.toModule ℂ W A (fun a ↦ χ a • (E a).subtype))
    (DirectSum.decomposeLinearEquiv (E) (y : A)) = χ a • x
  rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe]
  change (DirectSum.toModule ℂ W A (fun a ↦ χ a • (E a).subtype))
    (DirectSum.lof ℂ W (E) a y) = χ a • x
  simp only [DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.subtype_apply] <;> rfl

theorem homogeneous_induction {p : A → Prop} (h : Supported T W)
    (mem : ∀ a : W, ∀ x ∈ E a, p x) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x+y)) (x : A) : p x := by
  have hx : x ∈ ⨆ a : W, E a := h.symm ▸ Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem a y hy => exact mem a y hy
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy

/-- An additive change of degrees gives a derivation, including on the
generalized eigenspaces of a nonsemisimple operator. -/
def transformed (h : Supported T W) (f : W →ₗ[ℤ] ℂ) : Derivation ℂ A A :=
  Derivation.mk' (diagonal T W h f) fun x y ↦ by
    induction x using homogeneous_induction T W h with
    | zero => simp
    | add x z hx hz => simp only [add_mul, map_add, mul_add, smul_eq_mul, hx, hz]; abel
    | mem a x hx =>
      induction y using homogeneous_induction T W h with
      | zero => simp
      | add y z hy hz => simp only [add_mul, map_add, mul_add, smul_eq_mul, hy, hz]; abel
      | mem b y hy =>
        rw [diagonal_apply T W h f (a+b) (RationalComodule.product_mem_tangentGenEigenspace T _ _ hx hy), diagonal_apply T W h f a hx,
          diagonal_apply T W h f b hy, map_add, add_smul, smul_eq_mul, smul_eq_mul,
          mul_smul_comm, mul_smul_comm, mul_comm y x, add_comm]

end ClassicalFPP.WeightLattice
