import ClassicalFPP.Sl2ExtremalSpectrum
import Mathlib.Algebra.Order.Group.Abs

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

open LieModule Module

namespace ClassicalFPP.Sl2Spectrum

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]

private theorem eigenvalue_inclusion (P : LieSubmodule ℂ g V) (h : g) (u : ℂ)
    (hu : (LieModule.toEnd ℂ g P h).HasEigenvalue u) :
    (LieModule.toEnd ℂ g V h).HasEigenvalue u := by
  obtain ⟨w, hw⟩ := hu.exists_hasEigenvector
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := (w : V))
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · exact congrArg Subtype.val hw.apply_eq_smul
  · intro hz
    exact hw.2 (Subtype.ext hz)

/-- The spectrum on the original space is the union of the spectra on complementary invariant subspaces. -/
theorem eigenvalue_iff_of_complementary (P Q : LieSubmodule ℂ g V)
    (hPQ : IsCompl P.toSubmodule Q.toSubmodule) (h : g) (u : ℂ) :
    (LieModule.toEnd ℂ g V h).HasEigenvalue u ↔
      (LieModule.toEnd ℂ g P h).HasEigenvalue u ∨
        (LieModule.toEnd ℂ g Q h).HasEigenvalue u := by
  constructor
  · intro hu
    obtain ⟨w, hw⟩ := hu.exists_hasEigenvector
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp
      (show w ∈ P.toSubmodule ⊔ Q.toSubmodule from by rw [hPQ.sup_eq_top]; trivial)
    have hHw : ⁅h, w⁆ = u • w := hw.apply_eq_smul
    have hpδ : ⁅h, p⁆ - u • p ∈ P := P.sub_mem (P.lie_mem hp) (P.smul_mem u hp)
    have hqδ : ⁅h, q⁆ - u • q ∈ Q := Q.sub_mem (Q.lie_mem hq) (Q.smul_mem u hq)
    have hz : (⁅h, p⁆ - u • p) + (⁅h, q⁆ - u • q) = 0 := by
      calc
        _ = ⁅h, p + q⁆ - u • (p + q) := by rw [lie_add, smul_add]; module
        _ = 0 := by rw [hpq, hHw, sub_self]
    have hδp : ⁅h, p⁆ - u • p = 0 := by
      apply Submodule.disjoint_def.mp hPQ.disjoint _ hpδ
      rw [eq_neg_of_add_eq_zero_left hz]
      exact Q.neg_mem hqδ
    have hδq : ⁅h, q⁆ - u • q = 0 := by simpa only [hδp, zero_add] using hz
    by_cases hp0 : p = 0
    · right
      have hq0 : q ≠ 0 := by
        intro hq0
        apply hw.2
        rw [← hpq, hp0, hq0, zero_add]
      apply Module.End.hasEigenvalue_of_hasEigenvector (x := (⟨q, hq⟩ : Q))
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
      · exact Subtype.ext (sub_eq_zero.mp hδq)
      · intro hz
        exact hq0 (congrArg Subtype.val hz)
    · left
      apply Module.End.hasEigenvalue_of_hasEigenvector (x := (⟨p, hp⟩ : P))
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
      · exact Subtype.ext (sub_eq_zero.mp hδp)
      · intro hz
        exact hp0 (congrArg Subtype.val hz)
  · intro hu
    exact hu.elim (eigenvalue_inclusion P h u) (eigenvalue_inclusion Q h u)

variable {h e f : g} (ht : IsSl2Triple h e f) (hspan : ht.toLieSubalgebra ℂ = ⊤)
  (k : ℝ) (hk : 0 < k) (P Q : LieSubmodule ℂ g V)
  (hPQ : IsCompl P.toSubmodule Q.toSubmodule)
  [hP : LieModule.IsIrreducible ℂ g P] [hQ : LieModule.IsIrreducible ℂ g Q]
  (vP : P) (hvP : vP ≠ 0) (hhP : ⁅h, vP⁆ = (k : ℂ) • vP) (hfP : ⁅f, vP⁆ = 0)
  (vQ : Q) (HQ : ht.HasPrimitiveVectorWith vQ (-(k : ℂ)))

include ht hspan hk hPQ hP hQ hvP hhP hfP HQ

/-- Both extremal constituents are retained inside the original representation space. -/
theorem two_oriented_spectrum (u : ℂ) :
    (LieModule.toEnd ℂ g V h).HasEigenvalue u ↔
      (∃ n : ℕ, u = (k : ℂ) + 2 * (n : ℂ)) ∨
        (∃ n : ℕ, u = -(k : ℂ) - 2 * (n : ℂ)) := by
  exact (eigenvalue_iff_of_complementary P Q hPQ h u).trans (or_congr
    (lowest_spectrum ht hspan k hk vP hvP hhP hfP u)
    (highest_spectrum ht hspan (-(k : ℂ)) vQ HQ (by simpa using neg_neg_of_pos hk) u))

/-- The absolute spectral bound follows from the original lowest- and highest-weight constituents. -/
theorem abs_re_ge_of_two_extremal_constituents (u : ℂ)
    (hu : (LieModule.toEnd ℂ g V h).HasEigenvalue u) : k ≤ |u.re| := by
  rcases (two_oriented_spectrum ht hspan k hk P Q hPQ vP hvP hhP hfP vQ HQ u).mp hu with
    ⟨n, hn⟩ | ⟨n, hn⟩
  all_goals
    have hr := congrArg Complex.re hn
    norm_num at hr
    have hn0 := Nat.cast_nonneg (α := ℝ) n
    have h₁ := le_abs_self u.re
    have h₂ := neg_le_abs u.re
    linarith

end ClassicalFPP.Sl2Spectrum
