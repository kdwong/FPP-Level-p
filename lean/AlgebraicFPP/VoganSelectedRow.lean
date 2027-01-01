import SharedGK.Modules.Basic
import AlgebraicFPP.VoganSmallTypes
import AlgebraicFPP.AngularOrders

/-! The index in Definition 7.6 of Vogan is one in the selected
factor. Its size must be at least two. We identify this factor, including
the determinant convention on the orthogonal residual group. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 330000

namespace ClassicalFPP.SectionNine
namespace Rows
open TypeC

variable {n : ℕ} {μ τ : Fin n → ℕ} {k : ℕ} {F : Factor}

theorem two_copies {i j : Fin n} (h : i < j)
    (hi : μ i = k) (hj : μ j = k) : 2 ≤ TypeC.multiplicity μ k := by
  unfold TypeC.multiplicity
  change 1 < (Finset.univ.filter fun i ↦ μ i = k).card
  rw [Finset.one_lt_card]
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,
    j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩, h.ne⟩

/-- Orthogonal highest weight of the corresponding relatively small type.
The indices zero and one distinguish the two real characters. -/
def orthogonalSmall (μ : Fin n → ℕ) (k : ℕ) : Fin n → ℕ :=
  if 2 ≤ k then adjointRow μ k
  else if k = 1 then complement (symmetricRow (complement μ)) else symmetricRow μ

theorem RealChange.selected (h : RealChange μ F (decide (k = 1)) τ)
    (hm : Admissible n μ) (hk : F.kind = realKind k) :
    2 ≤ TypeC.multiplicity (realDegrees μ) k ∧ τ = orthogonalSmall μ k := by
  by_cases h₂ : 2 ≤ k
  · rw [realKind, if_pos h₂] at hk
    rw [orthogonalSmall, if_pos h₂, realDegrees_positive hm (by omega : 0 < k)]
    generalize he : decide (k = 1) = b at h
    cases h with
    | @complex i j hi _ hf =>
      rw [hk] at hf
      have hj : μ j = k := by
        have h₀ : (k : ℝ) = (μ j : ℝ) := by linarith [FactorKind.complex.inj hf]
        exact_mod_cast h₀.symm
      exact ⟨two_copies hi.lt (hi.same.trans hj) hj, hi.adjointRow_eq.trans (by rw [hj])⟩
    | even _ _ hf | oddParity _ _ hf => rw [hk] at hf; contradiction
  rw [orthogonalSmall, if_neg h₂]
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · rw [realKind, if_neg h₂] at hk
    rw [realDegrees_even hm, if_neg (by decide : (0:ℕ) ≠ 1)]
    change RealChange μ F false τ at h
    cases h with
    | complex _ _ hf => rw [hk] at hf; contradiction
    | even _ h _ => exact ⟨by unfold evenCount; have := h.room; omega, h.symmetricRow_eq⟩
    | oddParity he _ _ => contradiction
  · rw [realKind, if_neg h₂] at hk
    rw [realDegrees_odd hm, if_pos rfl, ← complement_even hm]
    change RealChange μ F true τ at h
    cases h with
    | complex _ _ hf => rw [hk] at hf; contradiction
    | even he _ _ => contradiction
    | oddParity _ h _ =>
      exact ⟨by unfold evenCount; have := h.room; omega, congrArg complement h.symmetricRow_eq⟩

end Rows
namespace TypeC
open Rows

variable {n : ℕ} {μ τ : Fin n → ℕ} {k : ℕ} {F : Factor}

/-- The zero entries constitute the quaternionic residual factor. -/
def symplecticSmall (μ : Fin n → ℕ) (k : ℕ) : Fin n → ℕ :=
  if k = 0 then alternatingRow μ else adjointRow μ k

theorem Change.selected (h : Change μ F τ) (hk : F.kind = quaternionicKind k) :
    2 ≤ TypeC.multiplicity μ k ∧ τ = symplecticSmall μ k := by
  by_cases h₀ : k = 0
  · subst k
    rw [quaternionicKind, if_pos rfl] at hk
    rw [symplecticSmall, if_pos rfl]
    cases h with
    | complex _ hf => rw [hk] at hf; contradiction
    | @residual i j hi _ =>
      have hj : μ j = 0 := Nat.eq_zero_of_le_zero ((hi.order hi.lt.le).trans_eq hi.empty)
      exact ⟨two_copies hi.lt hi.empty hj, hi.alternatingRow_eq⟩
  rw [quaternionicKind, if_neg h₀] at hk
  rw [symplecticSmall, if_neg h₀]
  cases h with
  | residual _ hf => rw [hk] at hf; contradiction
  | @complex i j hi hf =>
    rw [hk] at hf
    have hj : μ j = k := by
      have h₁ : (k : ℝ) = (μ j : ℝ) := by linarith [FactorKind.complex.inj hf]
      exact_mod_cast h₁.symm
    exact ⟨two_copies hi.lt (hi.same.trans hj) hj, hi.adjointRow_eq.trans (by rw [hj])⟩

end TypeC

#print axioms Rows.RealChange.selected
#print axioms TypeC.Change.selected

end ClassicalFPP.SectionNine
