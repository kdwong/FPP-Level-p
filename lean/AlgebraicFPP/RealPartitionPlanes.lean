import SharedGK.Modules.Basic
import AlgebraicFPP.RealPlaneDegrees
import ClassicalFPP.SectionNineRestrictionRows
import ClassicalFPP.SectionNineShortRoots

/-! The short representative of an orthogonal partition and its plane degrees. -/
noncomputable section
namespace ClassicalFPP.SectionNine.TypeBD
open Rows TypeC
variable {N n : ℕ} {odd : Bool}

/-- Extend the list of plane degrees by zero on the unused rows. -/
def planePartition (N : ℕ) (v : Fin n → ℕ) (i : Fin N) : ℕ :=
  if h : i.val < n then v ⟨i.val,h⟩ else 0

theorem planePartition_antitone {v : Fin n → ℕ} (hv : Antitone v) :
    Antitone (planePartition N v) := by
  intro i j hij
  by_cases hj : j.val < n
  · have hi : i.val < n := lt_of_le_of_lt hij hj
    rw [planePartition,dif_pos hj,planePartition,dif_pos hi]
    exact hv (show (⟨i.val,hi⟩ : Fin n) ≤ ⟨j.val,hj⟩ from hij)
  rw [planePartition,dif_neg hj]
  exact Nat.zero_le _

theorem planePartition_short {v : Fin n → ℕ} (hv : Antitone v) :
    column (planePartition N v) 1 ≤ n := by
  by_contra! h
  have hu : column (planePartition N v) 1 ≤ N := by
    unfold column
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hp := (below_column (planePartition_antitone hv) 1
    (⟨n,lt_of_lt_of_le h hu⟩ : Fin N)).mp h
  simp [planePartition] at hp

theorem planePartition_admissible (hN : N = 2*n + odd.toNat)
    {v : Fin n → ℕ} (hv : Antitone v) : Admissible N (planePartition N v) := by
  refine ⟨planePartition_antitone hv,?_⟩
  have := planePartition_short (N := N) hv
  have := two_le_one (planePartition N v)
  omega

theorem planeRow_planePartition (hN : N = 2*n + odd.toNat) (v : Fin n → ℕ) :
    planeRow hN (planePartition N v) = row v := by
  funext i
  simp [planeRow,planePartition,row,i.isLt]

theorem planeRow_restrictRow (hN : N = 2*n + odd.toNat) (hn : n ≤ N)
    {μ : Fin N → ℕ} (hm : Admissible N μ) (hs : column μ 1 ≤ n) :
    planeRow hN μ = row (restrictRow hn μ) := by
  have hl : length μ = column μ 1 := by unfold length; omega
  funext i
  change (μ (Fin.castLE hn i) : ℝ) = (restrictRow hn μ i : ℝ)
  rw [restrictRow,hl]
  split
  · rfl
  next h =>
    have ht := below_column hm.1 1 (Fin.castLE hn i)
    simp only [Fin.val_castLE] at ht
    rw [show μ (Fin.castLE hn i) = 0 by omega]

end ClassicalFPP.SectionNine.TypeBD
