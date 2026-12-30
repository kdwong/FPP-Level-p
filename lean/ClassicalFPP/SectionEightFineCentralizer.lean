import ClassicalFPP.SectionEightFineAxes

/-! At the possible zero content the skew condition eliminates the only off-diagonal pair of entries. -/
noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
namespace ClassicalFPP.SectionEight
open CompactFactor SectionSix
variable {n : ℕ} (S : Sites (Fin n))
local notation "J" => Fin n ⊕ Fin n
local notation "opp" => opposite (n := n)
namespace Sites

local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (opp))
local notation "R" => orthogonalPairingRootVector (opp) opposite_twice

private theorem opposite_entry (X : L) (i : J) : X.val i (opposite i) = 0 := by
  have h := (mem_orthogonalPairingLieAlgebra_iff (opp) opposite_twice _).mp
    X.property i (opposite i)
  rw [opposite_twice i] at h
  have hz : (2:ℂ) * X.val i (opposite i) = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

private theorem opposed_zero_axes (i k : Fin n) (h : (S.content i : ℂ) = -(S.content k : ℂ)) :
    i = k := by
  have h' := congrArg Complex.re h
  rw [Complex.neg_re,Complex.ofReal_re,Complex.ofReal_re] at h'
  have hi := S.nonnegative i
  have hk := S.nonnegative k
  exact S.injective (((S.content_zero_iff i).mp (by linarith)).trans
    ((S.content_zero_iff k).mp (by linarith)).symm)

theorem fine_stable (X : L) (hc : ⁅X.val,diagonal S.fineEigen⁆ = 0) :
    ⁅X.val,diagonal S.fineSign⁆ = 0 := by
  rw [commute_diagonal_iff] at hc ⊢
  intro b c hn
  have h := hc _ _ hn
  rcases S.fineAxis_cases b with ⟨i,rfl⟩|⟨i,rfl⟩ <;>
    rcases S.fineAxis_cases c with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [S.fineAxis_sign,S.fineAxis_sign]
  · rw [S.fineEigen_opposite,S.fineAxis_eigen,S.fineAxis_eigen] at h
    obtain rfl := S.opposed_zero_axes i k h
    exact (hn (opposite_entry X _)).elim
  · rw [S.fineEigen_opposite,S.fineAxis_eigen,S.fineAxis_eigen] at h
    have hik := S.opposed_zero_axes k i h.symm
    subst i
    have hz := opposite_entry X (opposite (S.fineAxis k))
    rw [opposite_twice] at hz
    exact (hn hz).elim
  rw [S.fineSign_opposite,S.fineSign_opposite,S.fineAxis_sign,S.fineAxis_sign]

theorem fine_unit (i k : Fin n) (h : S.content i = S.content k) :
    ⁅(R (S.fineAxis i) (S.fineAxis k)).val,diagonal S.fineEigen⁆ = 0 := by
  rw [commute_diagonal_iff]
  intro u v hn
  rcases S.fineLevel.locations i k u v hn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [S.fineAxis_eigen,S.fineAxis_eigen,h]
  rw [S.fineEigen_opposite,S.fineEigen_opposite,S.fineAxis_eigen,S.fineAxis_eigen,h]

end Sites

end ClassicalFPP.SectionEight
