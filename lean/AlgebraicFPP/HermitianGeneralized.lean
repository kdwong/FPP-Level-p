import ClassicalFPP.ComplexifiedHermitianForm
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! Generalized eigenvectors of a symmetric operator on a subspace of a
positive Hermitian space are eigenvectors. -/

noncomputable section
open Module
open scoped ComplexConjugate
namespace ClassicalFPP
set_option autoImplicit false

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (j : W →ₗ[ℂ] V) (T : End ℂ W)
  (hp : ∀ v : W, v ≠ 0 → 0 < (H (j v) (j v)).re)
  (hs : ∀ v w : W, H (j (T v)) (j w) = H (j v) (j (T w)))

include hp hs

theorem eigenvalue_eq_conj_of_symmetric {v : W} {z : ℂ} (hv : v ≠ 0)
    (he : T v = z • v) : conj z = z := by
  have h := hs v v
  rw [he,map_smul,map_smulₛₗ,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul] at h
  apply mul_right_cancel₀ _ h
  intro h0
  have hpos := hp v hv
  rw [h0,Complex.zero_re] at hpos
  exact (lt_irrefl _) hpos

theorem eigen_of_symmetric {v : W} {z : ℂ} (hv : v ∈ T.maxGenEigenspace z) :
    T v = z • v := by
  obtain ⟨n,hn⟩ := (T.mem_maxGenEigenspace z v).mp hv
  clear hv
  induction n generalizing v with
  | zero =>
    rw [pow_zero, End.one_apply] at hn
    rw [hn,map_zero,smul_zero]
  | succ n ih =>
    rw [pow_succ, End.mul_apply] at hn
    let w := (T - z • 1) v
    have hw : T w = z • w := ih hn
    have eq : w = T v - z • v := rfl
    by_cases h0 : w = 0
    · exact sub_eq_zero.mp (eq.symm.trans h0)
    have hr := eigenvalue_eq_conj_of_symmetric H j T hp hs h0 hw
    have hh : H (j w) (j w) = 0 := by
      calc
        _ = H (j (T v - z • v)) (j w) := congrArg (fun u ↦ H (j u) (j w)) eq
        _ = 0 := by
          rw [map_sub, map_sub, LinearMap.sub_apply, hs, hw, map_smul j,
            map_smul (H (j v)), map_smul j, map_smulₛₗ H, LinearMap.smul_apply]
          change z • H (j v) (j w) - conj z • H (j v) (j w) = 0
          rw [hr, sub_self]
    have hpos := hp w h0
    rw [hh,Complex.zero_re] at hpos
    exact (lt_irrefl _ hpos).elim

end ClassicalFPP
