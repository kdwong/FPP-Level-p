import AlgebraicFPP.ReflectionCurve
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Reflection and infinitesimal rotations of the larger factor. -/

noncomputable section
open Matrix
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ClassicalFPP.OrthogonalReflection

variable {I J : Type} [Fintype I] [Fintype J]

theorem orthogonal_column (M : Matrix I J ℝ) (h : Fintype.card J < Fintype.card I) :
    ∃ u : I → ℝ, u ≠ 0 ∧ ∀ j, u ⬝ᵥ (fun k ↦ M k j) = 0 := by
  let L : (I → ℝ) →ₗ[ℝ] (J → ℝ) :=
    { toFun := fun u j ↦ u ⬝ᵥ (fun k ↦ M k j)
      map_add' := fun u v ↦ funext fun j ↦ add_dotProduct _ _ _
      map_smul' := fun t u ↦ funext fun j ↦ smul_dotProduct _ _ _ }
  have hn := LinearMap.ker_ne_bot_of_finrank_lt (f := L)
    (by simpa only [Module.finrank_pi] using h)
  obtain ⟨u,hu,hu'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨u,hu',congrFun (LinearMap.mem_ker.mp hu)⟩

/-- Reflecting a rectangular matrix on the larger side is realized by
a path of infinitesimal rotations. Start with a normal perpendicular
to every column. If the path of normals meets zero, the final reflection
already fixes the matrix. -/
theorem rotation_curve (M : Matrix I J ℝ) (h : Fintype.card J < Fintype.card I)
    (v : I → ℝ) :
    ∃ p : ℝ → Matrix I J ℝ, p 0 = M ∧ p 1 = reflectMatrix v M ∧
      ∀ s : ℝ, ∃ Y : Matrix I I ℝ, Yᵀ = -Y ∧
        ∀ i j, HasDerivAt (fun t ↦ p t i j) ((Y * p s) i j) s := by
  obtain ⟨u,hne,hu⟩ := orthogonal_column M h
  let w (s : ℝ) := u + s • (v - u)
  have w₀ : w 0 = u := by simp [w]
  have w₁ : w 1 = v := by simp only [w, one_smul]; abel
  by_cases hn : ∀ s, w s ≠ 0
  · refine ⟨fun t ↦ reflectMatrix (w t) M,
      by simp only [w₀,reflectMatrix_fixed M hu], by simp only [w₁],fun s ↦ ?_⟩
    have hd (k : I) : HasDerivAt (fun t ↦ w t k) ((v-u) k) s := by
      simpa only [w,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul] using
        ((hasDerivAt_id' s).mul_const ((v-u) k)).const_add (u k)
    exact ⟨velocity (w s) (v-u),velocity_skew _ _,fun i j ↦
      reflected_derivative w (v-u) (fun k ↦ M k j) s (hn s) hd i⟩
  obtain ⟨s,hs⟩ := not_forall.mp hn
  have hz := not_not.mp hs
  have hs' : s ≠ 0 := by intro e; subst s; exact hne (w₀.symm.trans hz)
  have hv (j : J) : v ⬝ᵥ (fun k ↦ M k j) = 0 := by
    have eq := congrArg (fun x : I → ℝ ↦ x ⬝ᵥ (fun k ↦ M k j)) hz
    simp only [w,add_dotProduct,smul_dotProduct,sub_dotProduct,hu,zero_add,
      sub_zero,smul_eq_mul,zero_dotProduct] at eq
    exact (mul_eq_zero.mp eq).resolve_left hs'
  refine ⟨fun _ ↦ M,rfl,(reflectMatrix_fixed M hv).symm,fun s ↦
    ⟨0,by simp,fun i j ↦ ?_⟩⟩
  simpa using hasDerivAt_const s (M i j)

end ClassicalFPP.OrthogonalReflection
