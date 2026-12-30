import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Module

/-! The exchange coupling for the two commuting copies of sl₂.
The height function at the coordinate plane has weight (0,0)
in the representation of highest weight (2,2). -/

noncomputable section
open Module
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionSeven

/-- The three operators in a finite string, allowing the trivial
representation. The weights of the Cartan operator are doubled spins. -/
structure StringAction (V : Type*) [AddCommGroup V] [Module ℂ V] where
  h : End ℂ V
  e : End ℂ V
  f : End ℂ V
  ef : ∀ v, e (f v) = f (e v) + h v
  he : ∀ v, h (e v) = e (h v) + (2 : ℂ) • e v
  hf : ∀ v, h (f v) = f (h v) - (2 : ℂ) • f v

variable {P U V : Type*} [AddCommGroup P] [Module ℂ P]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

def diagonal (A : End ℂ P) (B : End ℂ U) : End ℂ (P ⊗[ℂ] U) :=
  A.rTensor U + B.lTensor P

@[simp] theorem diagonal_apply (A : End ℂ P) (B : End ℂ U) (p : P) (u : U) :
    diagonal A B (p ⊗ₜ[ℂ] u) = A p ⊗ₜ[ℂ] u + p ⊗ₜ[ℂ] B u := rfl

/-- The height vector p in the first factor and the highest vector u
in the second. A and B act in the first simple Lie algebra, C and D
in the second. Only the indicated commutations are needed. -/
structure Coupling (P U : Type*) [AddCommGroup P] [Module ℂ P]
    [AddCommGroup U] [Module ℂ U] (a b : ℂ) where
  A : StringAction P
  B : StringAction U
  C : StringAction P
  D : StringAction U
  p : P
  u : U
  first : A.h p = 0
  second : C.h p = 0
  first_string : A.e (A.e p) = 0
  second_string : C.e (C.e p) = 0
  raised : C.e p ≠ 0
  top : u ≠ 0
  h₁ : B.h u = a • u
  h₂ : D.h u = b • u
  e₁ : B.e u = 0
  e₂ : D.e u = 0
  he : Function.Commute A.h C.e
  eh : Function.Commute C.h A.e
  ee : Function.Commute C.e A.e
  hf : Function.Commute D.h B.f
  ef : Function.Commute D.e B.f

namespace Coupling

variable {a b : ℂ} (G : Coupling P U a b)

def highest (w : P ⊗[ℂ] U) : Prop :=
  diagonal G.A.h G.B.h w = a • w ∧ diagonal G.A.e G.B.e w = 0 ∧
  diagonal G.C.h G.D.h w = (b + 2) • w ∧ diagonal G.C.e G.D.e w = 0

/-- A vector of highest weight (a,b+2) in the tensor product. -/
def w : P ⊗[ℂ] U :=
  a • (G.C.e G.p ⊗ₜ[ℂ] G.u) - G.A.e (G.C.e G.p) ⊗ₜ[ℂ] G.B.f G.u

theorem highest_w : G.highest G.w := by
  have hA : G.A.h (G.C.e G.p) = 0 := by rw [G.he G.p, G.first, map_zero]
  have hC : G.C.h (G.C.e G.p) = (2 : ℂ) • G.C.e G.p := by
    rw [G.C.he, G.second, map_zero, zero_add]
  have eA : G.A.e (G.A.e (G.C.e G.p)) = 0 := by
    rw [← G.ee G.p, ← G.ee (G.A.e G.p), G.first_string, map_zero]
  have hAC : G.C.h (G.A.e (G.C.e G.p)) = (2 : ℂ) • G.A.e (G.C.e G.p) := by
    rw [G.eh, hC, map_smul]
  have eAC : G.C.e (G.A.e (G.C.e G.p)) = 0 := by
    rw [G.ee, G.second_string, map_zero]
  unfold highest w
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [map_sub, map_smul, diagonal_apply, G.A.he, G.B.hf, hA, G.h₁,
      map_zero, zero_add, TensorProduct.zero_tmul, TensorProduct.tmul_sub,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
    module
  · simp only [map_sub, map_smul, diagonal_apply, eA, G.e₁, G.B.ef,
      map_zero, G.h₁, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      zero_add, add_zero, TensorProduct.tmul_smul, sub_self]
  · rw [map_sub, map_smul, diagonal_apply, diagonal_apply, G.hf G.u, hC, hAC, G.h₂,
      map_smul]
    simp only [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
    module
  rw [map_sub, map_smul, diagonal_apply, diagonal_apply, eAC, G.ef G.u, G.e₂,
    G.second_string]
  simp

theorem raised_ne : G.C.e G.p ⊗ₜ[ℂ] G.u ≠ 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ G.raised
  intro h
  have eq := congrArg ((TensorProduct.lid ℂ U).toLinearMap.comp (f.rTensor U)) h
  exact G.top (by simpa [hf] using eq)

/-- Evaluation of the lowered vector. Adjointness is needed only
for the second simple root and for the Cartan operator on P. -/
theorem pairing (ha : a ≠ 0) (H : P ⊗[ℂ] U →ₗ⋆[ℂ] P ⊗[ℂ] U →ₗ[ℂ] ℂ)
    (hp : ∀ x, x ≠ 0 → 0 < (H x x).re)
    (hh : ∀ x y, H x (G.A.h.rTensor U y) = H (G.A.h.rTensor U x) y)
    (he : ∀ x y, H x (diagonal G.C.f G.D.f y) = H (diagonal G.C.e G.D.e x) y) :
    H (G.p ⊗ₜ[ℂ] G.u) (diagonal G.C.f G.D.f G.w) ≠ 0 := by
  have hz : G.A.h (G.C.e G.p) = 0 := by rw [G.he G.p, G.first, map_zero]
  have ho : H (G.C.e G.p ⊗ₜ[ℂ] G.u) (G.A.e (G.C.e G.p) ⊗ₜ[ℂ] G.B.f G.u) = 0 := by
    have ht := hh (G.C.e G.p ⊗ₜ[ℂ] G.u) (G.A.e (G.C.e G.p) ⊗ₜ[ℂ] G.B.f G.u)
    simp only [LinearMap.rTensor_tmul, G.A.he, hz, map_zero, zero_add,
      ← TensorProduct.smul_tmul', map_smul, TensorProduct.zero_tmul,
      LinearMap.zero_apply, smul_eq_mul] at ht
    exact (mul_eq_zero.mp ht).resolve_left (by norm_num)
  rw [he, diagonal_apply, G.e₂, TensorProduct.tmul_zero, add_zero, w, map_sub, ho, sub_zero,
    map_smul, smul_eq_mul]
  exact mul_ne_zero ha (fun h ↦ (hp _ G.raised_ne).ne (by rw [h, Complex.zero_re]))

end Coupling
end ClassicalFPP.SectionSeven
