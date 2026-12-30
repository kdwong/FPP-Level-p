import ClassicalFPP.SectionFourMatrixTensorOccurrence

/-! Extremal row conditions for integral matrix tensor products. -/
noncomputable section
open LieAlgebra LieModule Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryPieri
open SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
local notation "M[" r "]" => Matrix (Fin r) (Fin r) ℂ

/-- The weight is the difference of the two rows. In every root
direction at least one of the two opposite root vectors kills $w$. -/
def RowExtremal (σ : (M[n]) →ₗ⁅ℂ⁆ Module.End ℂ W)
    (a b : Fin n → ℝ) (w : W) : Prop :=
  w ≠ 0 ∧ (∀ x : Fin n → ℂ, σ (diagonal x) w =
    (∑ i, ((b i : ℂ) - (a i : ℂ)) * x i) • w) ∧
    ∀ i j, i < j → σ (single i j 1) w = 0 ∨ σ (single j i 1) w = 0

/-- Dominance of the new row gives the requisite power of each
raising operator by the rank-one string through $w$. -/
theorem RowExtremal.conditions [FiniteDimensional ℂ W]
    {σ : (M[n+1]) →ₗ⁅ℂ⁆ Module.End ℂ W}
    {a b : Fin (n+1) → ℤ} {w : W}
    (hw : RowExtremal σ (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) w)
    (hb : Antitone b) : MatrixWeightRootConditions σ a b w := by
  have hw' (x : Fin (n+1) → ℂ) : σ (diagonal x) w =
      (∑ i, ((b i - a i : ℤ) : ℂ) * x i) • w := by
    simpa only [Complex.ofReal_intCast,Int.cast_sub] using hw.2.1 x
  refine ⟨hw.1,hw',?_⟩
  intro i
  rcases hw.2.2 _ _ i.castSucc_lt_succ with he | hf
  · rw [pow_succ,Module.End.mul_apply,he,map_zero]
  letI : LieRingModule (M[n+1]) W := LieRingModule.compLieHom W σ
  letI : LieModule ℂ (M[n+1]) W := LieModule.compLieHom W σ
  have hdiag (j : Fin (n+1)) :
      ⁅single j j (1 : ℂ),w⁆ = ((b j - a j : ℤ) : ℂ) • w := by
    let H := matrixDiagonalUnit (n+1) j
    have h := hw' H.val.diag
    rw [H.property.diagonal_diag] at h
    change σ H.val w =
      matrixRowWeight (n+1) (fun k ↦ ((b k - a k : ℤ) : ℂ)) H • w at h
    change σ (single j j 1) w = _
    simpa only [H,matrixDiagonalUnit_coe,matrixRowWeight_diagonalUnit] using h
  let k := a i.castSucc - a i.succ - (b i.castSucc - b i.succ)
  have ht := TauCeti.isSl2Triple_matrix_single (S := ℂ) i.castSucc i.succ i.castSucc_lt_succ.ne
  have hp : ht.symm.HasPrimitiveVectorWith w (k : ℂ) := by
    refine ⟨hw.1,?_,hf⟩
    rw [neg_lie,sub_lie,hdiag,hdiag,← sub_smul,← neg_smul]
    congr 1
    simp only [k,Int.cast_sub]
    ring
  obtain ⟨l,hl⟩ := hp.exists_nat
  have hz : (σ (single i.castSucc i.succ 1) ^ (l+1)) w = 0 :=
    hp.pow_toEnd_f_eq_zero_of_eq_nat hl
  have hk : k = (l : ℤ) := by exact_mod_cast hl
  have hle : l + 1 ≤ (a i.castSucc - a i.succ).toNat + 1 := by
    have := hb i.castSucc_lt_succ.le
    unfold k at hk
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hle
  rw [hj,add_comm (l+1),pow_add,Module.End.mul_apply,hz,map_zero]

end UnitaryPieri

end ClassicalFPP
