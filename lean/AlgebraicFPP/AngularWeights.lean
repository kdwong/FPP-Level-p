import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.DirectSum.Decomposition

/-! Functions of a locally diagonalizable operator. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular

set_option autoImplicit false
set_option maxHeartbeats 430000

open Module
open scoped DirectSum

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Local diagonalizability with a prescribed set of possible weights. -/
structure Weights (L : End ℂ V) (D : Set ℂ) : Prop where
  span : (⨆ z : ℂ, L.eigenspace z) = ⊤
  mem : ∀ z v, L v = z • v → v ≠ 0 → z ∈ D

namespace Weights

variable {L : End ℂ V} {M : End ℂ W} {D : Set ℂ} (h : Weights L D)

include h in
theorem induction {p : V → Prop} (mem : ∀ z ∈ D, ∀ v, L v = z • v → p v)
    (zero : p 0) (add : ∀ v w, p v → p w → p (v+w)) (v : V) : p v := by
  have hv : v ∈ ⨆ z : ℂ, L.eigenspace z := h.span.symm ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem z x hx =>
    by_cases he : x = 0
    · exact he.symm ▸ zero
    have hs := Module.End.mem_eigenspace_iff.mp hx
    exact mem z (h.mem z x hs he) x hs
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy

private def decomposition : DirectSum.Decomposition (fun z : ℂ ↦ L.eigenspace z) :=
  (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    L.eigenspaces_iSupIndep h.span).chooseDecomposition

/-- The linear map with the indicated scalar on each weight space. -/
def multiplier (f : ℂ → ℂˣ) : End ℂ V := by
  letI := h.decomposition
  exact (DirectSum.toModule ℂ ℂ V (fun z ↦ (f z : ℂ) • (L.eigenspace z).subtype)).comp
    (DirectSum.decomposeLinearEquiv (fun z : ℂ ↦ L.eigenspace z)).toLinearMap

theorem multiplier_apply (f : ℂ → ℂˣ) (z : ℂ) {v : V} (hv : L v = z • v) :
    h.multiplier f v = (f z : ℂ) • v := by
  letI := h.decomposition
  let w : L.eigenspace z := ⟨v, Module.End.mem_eigenspace_iff.mpr hv⟩
  change DirectSum.toModule ℂ ℂ V (fun a ↦ (f a : ℂ) • (L.eigenspace a).subtype)
    (DirectSum.decomposeLinearEquiv (fun a : ℂ ↦ L.eigenspace a) (w : V)) = (f z : ℂ) • v
  rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe]
  change DirectSum.toModule ℂ ℂ V (fun a ↦ (f a : ℂ) • (L.eigenspace a).subtype)
    (DirectSum.lof ℂ ℂ (fun z : ℂ ↦ L.eigenspace z) z w) = (f z : ℂ) • v
  simp only [DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.subtype_apply] <;> rfl

theorem multiplier_inv (f : ℂ → ℂˣ) (v : V) :
    h.multiplier (fun z ↦ (f z)⁻¹) (h.multiplier f v) = v := by
  induction v using h.induction with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | mem z _ v hv =>
    rw [h.multiplier_apply f z hv, map_smul, h.multiplier_apply _ z hv, smul_smul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

theorem inv_multiplier (f : ℂ → ℂˣ) (v : V) :
    h.multiplier f (h.multiplier (fun z ↦ (f z)⁻¹) v) = v := by
  simpa only [inv_inv] using h.multiplier_inv (fun z ↦ (f z)⁻¹) v

theorem multiplier_natural {D' : Set ℂ} (k : Weights M D')
    (f : ℂ → ℂˣ) (e : V →ₗ[ℂ] W) (he : ∀ v, e (L v) = M (e v)) (v : V) :
    e (h.multiplier f v) = k.multiplier f (e v) := by
  induction v using h.induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | mem z _ v hv =>
    rw [h.multiplier_apply _ z hv, map_smul, k.multiplier_apply _ z (by rw [← he, hv, map_smul])]

theorem multiplier_even (f : ℂ → ℂˣ) (hf : ∀ z, f (-z) = f z) (e : End ℂ V)
    (he : (∀ v, L (e v) = e (L v)) ∨ (∀ v, L (e v) = -e (L v))) (v : V) :
    h.multiplier f (e v) = e (h.multiplier f v) := by
  rcases he with he | he
  · exact (h.multiplier_natural h f e (fun x ↦ (he x).symm) v).symm
  induction v using h.induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | mem z _ v hv =>
    have he' : L (e v) = (-z) • e v := by rw [he, hv, map_smul, neg_smul]
    rw [h.multiplier_apply _ _ he', h.multiplier_apply _ _ hv, map_smul, hf]

/-- A multiplier preserves every invariant subspace. Indeed, on the
quotient the induced operator is still spanned by eigenvectors. -/
theorem multiplier_mem (f : ℂ → ℂˣ) (A : Submodule ℂ V)
    (ha : A ≤ A.comap L) (x : V) (hx : x ∈ A) : h.multiplier f x ∈ A := by
  let T : End ℂ (V ⧸ A) := A.mapQ A L ha
  have hT (x : V) : A.mkQ (L x) = T (A.mkQ x) := rfl
  have ht : Weights T Set.univ := by
    refine ⟨top_unique ?_, fun _ _ _ _ ↦ Set.mem_univ _⟩
    intro y hy
    clear hy
    obtain ⟨v,rfl⟩ := A.mkQ_surjective y
    induction v using h.induction with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add v w hv hw => rw [map_add]; exact Submodule.add_mem _ hv hw
    | mem z _ v hv =>
      exact (le_iSup (fun a ↦ T.eigenspace a) z)
        (Module.End.mem_eigenspace_iff.mpr (by rw [← hT, hv, map_smul]))
  have h₀ : A.mkQ x = 0 := LinearMap.mem_ker.mp (by rw [Submodule.ker_mkQ]; exact hx)
  rw [← Submodule.ker_mkQ A, LinearMap.mem_ker, h.multiplier_natural ht f A.mkQ hT,
    h₀, map_zero]

end Weights
end ClassicalFPP.OrdinaryInduction.Angular
