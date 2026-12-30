import SharedGK.HermitianForms.NormalizedForms
import ClassicalFPP.SectionThreeUnitaryRay

/-! Values and indices of a Hermitian form after restriction to compact vectors. -/

noncomputable section
open Matrix
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 480000
namespace ClassicalFPP

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

namespace UnitaryBlockDatum.LocalForm

/-- Gram matrix on the given family of compact vectors, allowing linear dependence. -/
def ofLinearMap (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (hb : b.IsSymm) {m : ℕ}
    (f : (Fin m → ℂ) →ₗ[ℂ] W) : LocalForm where
  dim := m
  gram := LinearMap.toMatrixₛₗ₂' ℂ ((b.comp f).compl₂ f)
  hermitian := by
    apply Matrix.ext
    intro i j
    rw [Matrix.conjTranspose_apply,LinearMap.toMatrixₛₗ₂'_apply,LinearMap.toMatrixₛₗ₂'_apply]
    exact hb.eq _ _

variable (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (hb : b.IsSymm) {m : ℕ} (f : (Fin m → ℂ) →ₗ[ℂ] W)

theorem ofLinearMap_apply (v w : Fin m → ℂ) :
    matrixSesquilinear (ofLinearMap b hb f).gram v w = b (f v) (f w) := by
  let B : (Fin m → ℂ) →ₗ⋆[ℂ] (Fin m → ℂ) →ₗ[ℂ] ℂ := (b.comp f).compl₂ f
  have h : matrixSesquilinear (ofLinearMap b hb f).gram = B :=
    (Matrix.toLinearMapₛₗ₂' ℂ (starRingEnd ℂ) (RingHom.id ℂ)).apply_symm_apply B
  rw [h] <;> rfl

end UnitaryBlockDatum.LocalForm

variable {b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} {H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    {S : Submodule ℂ W} {T : Submodule ℂ V}

/-- Only definiteness on the test subspaces is needed for injectivity.
This also applies before quotienting by the radical of the inducing form. -/
theorem inertia_le_of_scaled_diagonal [FiniteDimensional ℂ T]
    (f : S →ₗ[ℂ] T) {c : ℝ} (hc : 0 < c)
    (he : ∀ v : S, (H (f v : V) (f v : V)).re = c * (b (v : W) (v : W)).re) :
    inertia b S ≤ inertia H T := by
  have h (s : ℝ) : definiteDimensions b S s ⊆ definiteDimensions H T s := by
    rintro n ⟨g,_,hg⟩
    have hp (x : Fin n → ℂ) (hx : x ≠ 0) :
        0 < s * (H (f (g x) : V) (f (g x) : V)).re := by
      rw [he,mul_left_comm]
      exact mul_pos hc (hg x hx)
    refine ⟨f.comp g,?_,hp⟩
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra ne
    have he' : f (g x) = 0 := hx
    have := hp x ne
    simp [he'] at this
  exact ⟨csSup_le_csSup' (definiteDimensions_bounded H T 1) (h 1),
    csSup_le_csSup' (definiteDimensions_bounded H T (-1)) (h (-1))⟩

open UnitaryBlockDatum in
theorem BottomLayerFormEmbedding.inertia_of_local_form [FiniteDimensional ℂ T]
    {c : ℝ} (E : BottomLayerFormEmbedding b H c S T) (hc : 0 < c)
    (hb : b.IsSymm) {m : ℕ} (f : (Fin m → ℂ) →ₗ[ℂ] S) :
    inertia (matrixSesquilinear (LocalForm.ofLinearMap b hb (S.subtype.comp f)).gram) ⊤ ≤
      inertia H T := by
  refine inertia_le_of_scaled_diagonal (E.map.comp (f.comp (⊤ : Submodule ℂ (Fin m → ℂ)).subtype)) hc ?_
  intro v
  have he := LocalForm.ofLinearMap_apply b hb (S.subtype.comp f) v.val v.val
  have hi : (H (E.map (f v.val) : V) (E.map (f v.val) : V)).re =
      c * (b (f v.val : W) (f v.val : W)).re := by
    rw [E.form_eq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact hi.trans (congrArg (fun z : ℂ ↦ c * z.re) he.symm)

end ClassicalFPP
