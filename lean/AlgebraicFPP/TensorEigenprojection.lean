import SharedGK.Modules.Basic
import ClassicalFPP.TensorLinearEquivCoordinates

/-! A family of linear projections detects an eigenvector of a coaction. -/
noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
namespace ClassicalFPP.SectionFour
private theorem tensor_eq_tmul_of_coordinates
    {V T I : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup T] [Module ℂ T] [Fintype I] [DecidableEq I]
    (e : V ≃ₗ[ℂ] (I → ℂ)) (t : V ⊗[ℂ] T) (v : V) (chi : T)
    (h : ∀ i, TensorProduct.lid ℂ T
      (((LinearMap.proj i).comp e.toLinearMap).rTensor T t) = e v i • chi) :
    t = v ⊗ₜ[ℂ] chi := by
  apply (tensorLinearEquivCoordinates (B := T) e).injective
  funext i
  rw [tensorLinearEquivCoordinates_component, tensorLinearEquivCoordinates_tmul]
  exact h i

private theorem scalarTensor_apply_of_factor
    {V W T : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup T] [Module ℂ T]
    (c : V →ₗ[ℂ] ℂ) (ell : W →ₗ[ℂ] ℂ) (p : V →ₗ[ℂ] W)
    (hc : c = ell.comp p) (t : V ⊗[ℂ] T) (u : W ⊗[ℂ] T)
    (hd : p.rTensor T t = u) :
    TensorProduct.lid ℂ T (c.rTensor T t) =
      TensorProduct.lid ℂ T (ell.rTensor T u) := by
  rw [hc, LinearMap.rTensor_comp_apply, hd]


theorem tensor_eigen_of_projections
    {V W T I : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup T] [Module ℂ T] [Fintype I] [DecidableEq I]
    (e : V ≃ₗ[ℂ] (I → ℂ)) (p : I → V →ₗ[ℂ] W) (ell : W →ₗ[ℂ] ℂ)
    (d : I → W →ₗ[ℂ] W ⊗[ℂ] T) (q : I) (v : V) (w : W) (t : V ⊗[ℂ] T) (χ : T)
    (he : e v = Pi.single q 1) (hell : ell w = 1)
    (hc : ∀ i, (LinearMap.proj i).comp e.toLinearMap = ell.comp (p i))
    (hp : ∀ i, p i v = if i = q then w else 0)
    (hd : ∀ i, (p i).rTensor T t = d i (p i v))
    (hw : d q w = w ⊗ₜ[ℂ] χ) : t = v ⊗ₜ[ℂ] χ := by
  refine tensor_eq_tmul_of_coordinates e t v χ ?_
  intro i
  refine (scalarTensor_apply_of_factor _ ell (p i) (hc i) t _ (hd i)).trans ?_
  rw [he,hp]
  by_cases hi : i = q
  · subst i
    rw [if_pos rfl,hw,LinearMap.rTensor_tmul,TensorProduct.lid_tmul,hell,Pi.single_eq_same]
  · simp [hi]

end ClassicalFPP.SectionFour
