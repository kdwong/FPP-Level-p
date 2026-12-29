import SharedGK.Modules.Basic
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

noncomputable section

open Module
open scoped DirectSum

namespace ClassicalFPP

variable {U V W X : Type*} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]

/-- Linear maps agreeing on a spanning family of eigenspaces agree everywhere. -/
theorem linearMap_eq_of_iSup_eigenspaces (A : End ℂ U)
    (hA : (⨆ a : ℂ, A.eigenspace a) = ⊤) {s t : U →ₗ[ℂ] V}
    (h : ∀ a u, u ∈ A.eigenspace a → s u = t u) : s = t := by
  apply sub_eq_zero.mp
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← hA]
  apply iSup_le
  intro a u hu
  exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h a u hu))

private def eigenspaceDecomposition (A : End ℂ U)
    (hA : (⨆ a : ℂ, A.eigenspace a) = ⊤) :
    DirectSum.Decomposition A.eigenspace :=
  (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top A.eigenspaces_iSupIndep
    hA).chooseDecomposition

/-- The projection to the indicated eigenspace along all other eigenspaces. -/
def eigenspaceProjection (A : End ℂ U) (hA : (⨆ a : ℂ, A.eigenspace a) = ⊤)
    (a : ℂ) : End ℂ U := by
  classical
  letI := eigenspaceDecomposition A hA
  exact (DirectSum.toModule ℂ ℂ U (fun b ↦ if a = b then (A.eigenspace b).subtype else 0)).comp
    (DirectSum.decomposeLinearEquiv A.eigenspace).toLinearMap

theorem eigenspaceProjection_apply_of_mem (A : End ℂ U) (hA : (⨆ a : ℂ, A.eigenspace a) = ⊤)
    (a b : ℂ) (u : U) (hu : u ∈ A.eigenspace b) :
    eigenspaceProjection A hA a u = if a = b then u else 0 := by
  classical
  letI := eigenspaceDecomposition A hA
  let x : A.eigenspace b := ⟨u, hu⟩
  change (DirectSum.toModule ℂ ℂ U (fun d ↦ if a = d then (A.eigenspace d).subtype else 0))
    (DirectSum.decomposeLinearEquiv A.eigenspace (x : U)) = _
  rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe]
  change (DirectSum.toModule ℂ ℂ U (fun d ↦ if a = d then (A.eigenspace d).subtype else 0))
    (DirectSum.lof ℂ ℂ (fun d ↦ ↥(A.eigenspace d)) b x) = _
  rw [DirectSum.toModule_lof]
  split_ifs <;> rfl

private theorem mem_eigenspace_of_intertwining {A : End ℂ U} {B : End ℂ V} {t : U →ₗ[ℂ] V}
    (ht : ∀ u, t (A u) = B (t u)) {b : ℂ} {u : U} (hu : u ∈ A.eigenspace b) :
    t u ∈ B.eigenspace b := by
  rw [End.mem_eigenspace_iff] at hu ⊢
  rw [← ht, hu, map_smul]

theorem eigenspaceProjection_natural {A : End ℂ U} {B : End ℂ V}
    (hA : (⨆ a : ℂ, A.eigenspace a) = ⊤) (hB : (⨆ a : ℂ, B.eigenspace a) = ⊤)
    (a : ℂ) (t : U →ₗ[ℂ] V) (ht : ∀ u, t (A u) = B (t u)) (u : U) :
    t (eigenspaceProjection A hA a u) = eigenspaceProjection B hB a (t u) := by
  classical
  have he : t.comp (eigenspaceProjection A hA a) =
      (eigenspaceProjection B hB a).comp t := by
    apply linearMap_eq_of_iSup_eigenspaces A hA
    intro b x hx
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      eigenspaceProjection_apply_of_mem _ _ _ _ _ hx,
      eigenspaceProjection_apply_of_mem _ _ _ _ _ (mem_eigenspace_of_intertwining ht hx)]
    split_ifs <;> simp
  exact LinearMap.congr_fun he u

theorem eigenspaceProjection_mem (A : End ℂ U) (hA : (⨆ a : ℂ, A.eigenspace a) = ⊤)
    (a : ℂ) (u : U) : eigenspaceProjection A hA a u ∈ A.eigenspace a := by
  classical
  have he : A.comp (eigenspaceProjection A hA a) =
      a • eigenspaceProjection A hA a := by
    apply linearMap_eq_of_iSup_eigenspaces A hA
    intro b x hx
    rw [LinearMap.comp_apply, LinearMap.smul_apply,
      eigenspaceProjection_apply_of_mem _ _ _ _ _ hx]
    by_cases hab : a = b
    · subst b
      simpa using End.mem_eigenspace_iff.mp hx
    · simp only [if_neg hab, map_zero, smul_zero]
  exact End.mem_eigenspace_iff.mpr (LinearMap.congr_fun he u)

section DiagonalPart

variable (A : End ℂ U) (B : End ℂ V)
  (hA : (⨆ a : ℂ, A.eigenspace a) = ⊤) (hB : (⨆ a : ℂ, B.eigenspace a) = ⊤)

/-- The linear map obtained by retaining the components with equal
eigenvalues in its domain and codomain. -/
def diagonalPart (s : U →ₗ[ℂ] V) : U →ₗ[ℂ] V := by
  classical
  letI := eigenspaceDecomposition A hA
  exact (DirectSum.toModule ℂ ℂ V (fun a ↦
    (eigenspaceProjection B hB a).comp (s.comp (A.eigenspace a).subtype))).comp
    (DirectSum.decomposeLinearEquiv A.eigenspace).toLinearMap

theorem diagonalPart_apply_of_mem (s : U →ₗ[ℂ] V) (a : ℂ) (u : U)
    (hu : u ∈ A.eigenspace a) : diagonalPart A B hA hB s u =
      eigenspaceProjection B hB a (s u) := by
  classical
  letI := eigenspaceDecomposition A hA
  let x : A.eigenspace a := ⟨u, hu⟩
  change (DirectSum.toModule ℂ ℂ V (fun b ↦
    (eigenspaceProjection B hB b).comp (s.comp (A.eigenspace b).subtype)))
    (DirectSum.decomposeLinearEquiv A.eigenspace (x : U)) = _
  rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe]
  change (DirectSum.toModule ℂ ℂ V (fun b ↦
    (eigenspaceProjection B hB b).comp (s.comp (A.eigenspace b).subtype)))
    (DirectSum.lof ℂ ℂ (fun b ↦ ↥(A.eigenspace b)) a x) = _
  rw [DirectSum.toModule_lof]
  rfl

theorem diagonalPart_intertwines (s : U →ₗ[ℂ] V) (u : U) :
    diagonalPart A B hA hB s (A u) = B (diagonalPart A B hA hB s u) := by
  let t := diagonalPart A B hA hB s
  have he : t.comp A = B.comp t := by
    apply linearMap_eq_of_iSup_eigenspaces A hA
    intro a x hx
    rw [LinearMap.comp_apply, LinearMap.comp_apply, End.mem_eigenspace_iff.mp hx, map_smul]
    change a • diagonalPart A B hA hB s x = B (diagonalPart A B hA hB s x)
    rw [diagonalPart_apply_of_mem A B hA hB s a x hx]
    exact (End.mem_eigenspace_iff.mp (eigenspaceProjection_mem B hB a (s x))).symm
  exact LinearMap.congr_fun he u

theorem diagonalPart_rightInverse (s : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] U)
    (hs : ∀ u, q (s u) = u) (hq : ∀ v, q (B v) = A (q v)) (u : U) :
    q (diagonalPart A B hA hB s u) = u := by
  have he : q.comp (diagonalPart A B hA hB s) = LinearMap.id := by
    apply linearMap_eq_of_iSup_eigenspaces A hA
    intro a x hx
    rw [LinearMap.comp_apply, diagonalPart_apply_of_mem A B hA hB s a x hx,
      eigenspaceProjection_natural hB hA a q hq, hs,
      eigenspaceProjection_apply_of_mem A hA a a x hx, if_pos rfl, LinearMap.id_apply]
  exact LinearMap.congr_fun he u

theorem diagonalPart_preserves_intertwining (s : U →ₗ[ℂ] V)
    (F : End ℂ U) (G : End ℂ V) (hF : ∀ u, F (A u) = A (F u))
    (hG : ∀ v, G (B v) = B (G v)) (hs : ∀ u, s (F u) = G (s u)) (u : U) :
    diagonalPart A B hA hB s (F u) = G (diagonalPart A B hA hB s u) := by
  let t := diagonalPart A B hA hB s
  have he : t.comp F = G.comp t := by
    apply linearMap_eq_of_iSup_eigenspaces A hA
    intro a x hx
    simp only [LinearMap.comp_apply, t]
    rw [diagonalPart_apply_of_mem _ _ _ _ _ _ _ (mem_eigenspace_of_intertwining hF hx),
      diagonalPart_apply_of_mem _ _ _ _ _ _ _ hx, eigenspaceProjection_natural hB hB a G hG, hs]
  exact LinearMap.congr_fun he u

end DiagonalPart

end ClassicalFPP
