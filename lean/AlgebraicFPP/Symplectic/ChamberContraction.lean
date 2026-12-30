import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Tactic.Abel

/-! Evaluation of the contraction with a compact invariant tensor. -/

noncomputable section
open scoped TensorProduct
set_option autoImplicit false

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Suppose that the kernel of a linear map is stable under the Lie
action and every compact invariant in the kernel has zero evaluation.
The same holds for the contraction with any compact invariant tensor. -/
theorem invariant_contraction {g h U V W Z : Type} [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
    (R : g →ₗ⁅ℂ⁆ Module.End ℂ V) (A : V →ₗ[ℂ] W) (E : V →ₗ[ℂ] Z)
    (k : h → g) (Y : U → g) (d : h → Module.End ℂ U)
    (f : U →ₗ[ℂ] V) (C : (U ⊗[ℂ] U) →ₗ[ℂ] V) (w : U ⊗[ℂ] U)
    (hC : ∀ v u, C (v ⊗ₜ[ℂ] u) = R (Y v) (f u))
    (hY : ∀ X v, ⁅k X,Y v⁆ = Y (d X v))
    (hf : ∀ X u, f (d X u) = R (k X) (f u))
    (hw : ∀ X, TensorProduct.map (d X) LinearMap.id w +
      TensorProduct.map LinearMap.id (d X) w = 0)
    (hA : ∀ u, A (f u) = 0)
    (hstable : ∀ X v, A v = 0 → A (R X v) = 0)
    (hfixed : ∀ v, (∀ X, R (k X) v = 0) → A v = 0 → E v = 0) :
    E (C w) = 0 := by
  have hcompact (X : h) (z : U ⊗[ℂ] U) :
      R (k X) (C z) =
        C (TensorProduct.map (d X) LinearMap.id z + TensorProduct.map LinearMap.id (d X) z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero,add_zero]
    | add y z hy hz =>
      simp only [map_add,hy,hz]
      abel
    | tmul v u =>
      simp only [TensorProduct.map_tmul,LinearMap.id_apply,map_add,hC,hf]
      have he := congrArg (fun B : Module.End ℂ V ↦ B (f u)) (R.map_lie (k X) (Y v))
      change R ⁅k X,Y v⁆ (f u) = R (k X) (R (Y v) (f u)) - R (Y v) (R (k X) (f u)) at he
      rw [hY] at he
      exact sub_eq_iff_eq_add.mp he.symm
  have hker (z : U ⊗[ℂ] U) : A (C z) = 0 := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y z hy hz => simp only [map_add,hy,hz,add_zero]
    | tmul v u => rw [hC]; exact hstable _ _ (hA u)
  exact hfixed _ (fun X ↦ (hcompact X w).trans ((congrArg C (hw X)).trans C.map_zero)) (hker w)

end ClassicalFPP.SectionFive.Chamber
