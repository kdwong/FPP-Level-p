import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Real.Sqrt

noncomputable section
open LieAlgebra Module Polynomial Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CartanPair

variable {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]

private theorem spectral_map (f : Module.End ℝ g) (u : ℝ → ℝ) :
    ∃ S : Module.End ℝ g, ∀ r : ℝ, ∀ v : g, f v = r • v → S v = u r • v := by
  classical
  let s := (Module.End.finite_spectrum f).toFinset
  let p := Lagrange.interpolate s id u
  refine ⟨aeval f p,fun r v hv ↦ ?_⟩
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul hv]
  by_cases hz : v = 0
  · simp only [hz, smul_zero]
  have he : f.HasEigenvector r v := ⟨Module.End.mem_eigenspace_iff.mpr hv,hz⟩
  have hr : r ∈ s := (Set.Finite.mem_toFinset _).mpr (Module.End.hasEigenvalue_of_hasEigenvector he).mem_spectrum
  have hp : p.eval r = u r := Lagrange.eval_interpolate_at_node
    (r := u) (v := id) (Set.injOn_id _) hr
  rw [hp]

/-- The positive square root of a diagonalizable Lie automorphism
with positive real eigenvalues is a Lie automorphism. -/
theorem positive_square_root {ι : Type} (T : g ≃ₗ⁅ℝ⁆ g) (b : Basis ι ℝ g)
    (c : ι → ℝ) (hp : ∀ i, 0 < c i) (he : ∀ i, T (b i) = c i • b i) :
    ∃ S : g ≃ₗ⁅ℝ⁆ g, ∀ r : ℝ, ∀ v : g, T v = r • v → S v = √r • v := by
  obtain ⟨S,hS⟩ := spectral_map T.toLinearMap Real.sqrt
  have hs (i : ι) : S (b i) = √(c i) • b i := hS _ _ (he i)
  have hsq : S.comp S = T.toLinearMap := by
    apply b.ext
    intro i
    change S (S (b i)) = T (b i)
    rw [hs, map_smul, hs, smul_smul, Real.mul_self_sqrt (hp i).le, he]
  have hi : Function.Injective S := by
    intro x y h
    apply (show Function.Injective T.toLinearMap from T.injective)
    rw [← hsq, LinearMap.comp_apply, LinearMap.comp_apply,h]
  let F : g →ₗ[ℝ] g →ₗ[ℝ] g := LinearMap.mk₂ ℝ
    (fun x y ↦ S ⁅x,y⁆)
    (fun _ _ _ ↦ by rw [add_lie,map_add]) (fun _ _ _ ↦ by rw [smul_lie,map_smul])
    (fun _ _ _ ↦ by rw [lie_add,map_add]) (fun _ _ _ ↦ by rw [lie_smul,map_smul])
  let G : g →ₗ[ℝ] g →ₗ[ℝ] g := LinearMap.mk₂ ℝ
    (fun x y ↦ ⁅S x,S y⁆)
    (fun _ _ _ ↦ by rw [map_add,add_lie]) (fun _ _ _ ↦ by rw [map_smul,smul_lie])
    (fun _ _ _ ↦ by rw [map_add,lie_add]) (fun _ _ _ ↦ by rw [map_smul,lie_smul])
  have hbr : F = G := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    have hv : T ⁅b i,b j⁆ = (c i * c j) • ⁅b i,b j⁆ := by
      rw [T.map_lie,he,he,smul_lie,lie_smul,smul_smul]
    change S ⁅b i,b j⁆ = ⁅S (b i),S (b j)⁆
    rw [hS _ _ hv,Real.sqrt_mul (hp i).le,hs,hs,smul_lie,lie_smul,smul_smul]
  let l : g →ₗ⁅ℝ⁆ g := { S with
    map_lie' := by
      intro x y
      exact LinearMap.congr_fun (LinearMap.congr_fun hbr x) y }
  exact ⟨LieEquiv.ofBijective l ⟨hi,LinearMap.surjective_of_injective hi⟩,hS⟩

end ClassicalFPP.CartanPair
