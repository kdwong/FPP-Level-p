import ClassicalFPP.SectionFiveQuaternionicSplitVectors
import Mathlib.Tactic.LinearCombination

/-! The entries of a noncompact symplectic matrix on the paired axes. -/
noncomputable section
open Matrix LieAlgebra
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The symplectic block identities on an arbitrary finite index set. -/
private theorem quaternionic_symplectic_blocks {I : Type} [Fintype I] [DecidableEq I]
    (X : LieAlgebra.Symplectic.sp I ℂ) :
    X.val.toBlocks₁₂.IsSymm ∧ X.val.toBlocks₂₁.IsSymm ∧
      X.val.toBlocks₂₂ = -X.val.toBlocks₁₁.transpose := by
  have h := X.property
  change X.val ∈ skewAdjointMatricesLieSubalgebra (Matrix.J I ℂ) at h
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at h
  change X.val.transpose * Matrix.J I ℂ = Matrix.J I ℂ * (-X.val) at h
  rw [← Matrix.fromBlocks_toBlocks X.val] at h
  simp only [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, neg_zero, add_zero, zero_add] at h
  have hb := congrArg Matrix.toBlocks₂₂ h
  have hc := congrArg Matrix.toBlocks₁₁ h
  simp only [Matrix.toBlocks_fromBlocks₂₂] at hb
  simp only [Matrix.toBlocks_fromBlocks₁₁] at hc
  refine ⟨neg_injective hb, hc, ?_⟩
  simpa only [Matrix.toBlocks_fromBlocks₁₂] using (congrArg Matrix.toBlocks₁₂ h).symm

variable (s m : ℕ)
local notation "J" => Fin (s + m) ⊕ Fin s
local notation "I" => J ⊕ J
local notation "p" i:max => (Sum.inl (Fin.castAdd m i) : J)
local notation "n" i:max => (Sum.inr i : J)
local notation "u" i:max => (Sum.inl (p i) : I)
local notation "v" i:max => (Sum.inl (n i) : I)
local notation "w" i:max => (Sum.inr (p i) : I)
local notation "z" i:max => (Sum.inr (n i) : I)
local notation "V" => quaternionicResidualSplitVector s m

/-- The sign of an original quaternionic axis, repeated in both
halves of the defining symplectic space. -/
def quaternionicAxisPositive : I → Bool := Sum.elim Sum.isLeft Sum.isLeft

local notation "ε" => quaternionicAxisPositive s m

private theorem split_column_first (M : Matrix I I ℂ) (i : Fin s) (j : I) :
    M.mulVec (V i (1,0)) j = M j (u i) + M j (v i) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, quaternionicResidualSplitVector,
    Pi.single_apply]

private theorem split_column_second (M : Matrix I I ℂ) (i : Fin s) (j : I) :
    M.mulVec (V i (0,1)) j = M j (w i) - M j (z i) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, quaternionicResidualSplitVector,
    Pi.single_apply, sub_eq_add_neg]

/-- Suppose a symplectic matrix exchanges the two signature spaces
and preserves every positive split plane. Its entries from the negative
axes to their paired positive axes determine the matrix. -/
theorem quaternionic_cross_zero (X : LieAlgebra.Symplectic.sp J ℂ)
    (hoff : ∀ a b, ε a = ε b → X.val a b = 0)
    (hplane : ∀ (i : Fin s) (t : ℂ × ℂ), ∃ y, X.val.mulVec (V i t) = V i y)
    (hzero : ∀ i : Fin s, X.val (u i) (v i) = 0) : X = 0 := by
  obtain ⟨hb, hc, hd⟩ := quaternionic_symplectic_blocks X
  have h₁ (a b : J) : X.val (.inl a) (.inr b) = X.val (.inl b) (.inr a) :=
    congrArg (fun M : Matrix J J ℂ ↦ M b a) hb
  have h₂ (a b : J) : X.val (.inr a) (.inl b) = X.val (.inr b) (.inl a) :=
    congrArg (fun M : Matrix J J ℂ ↦ M b a) hc
  have h₃ (a b : J) : X.val (.inr a) (.inr b) = -X.val (.inl b) (.inl a) :=
    congrArg (fun M : Matrix J J ℂ ↦ M a b) hd
  have hcol (i : Fin s) (j : I) : X.val j (v i) = 0 ∧ X.val j (z i) = 0 := by
    obtain ⟨⟨a,b⟩, he⟩ := hplane i (1,0)
    obtain ⟨⟨c,d⟩, hf⟩ := hplane i (0,1)
    have h (k : I) := (split_column_first s m X.val i k).symm.trans (congrFun he k)
    have h' (k : I) := (split_column_second s m X.val i k).symm.trans (congrFun hf k)
    have ha := h (u i)
    have hv := h (v i)
    have hbw := h (w i)
    have hbz := h (z i)
    have hcu := h' (u i)
    have hcv := h' (v i)
    have hdw := h' (w i)
    rw [hoff (u i) (u i) rfl, hzero] at ha
    rw [hoff (v i) (v i) rfl] at hv
    rw [hoff (w i) (u i) rfl, h₂ (p i) (n i)] at hbw
    rw [hoff (z i) (v i) rfl] at hbz
    rw [hoff (u i) (w i) rfl, h₁ (p i) (n i)] at hcu
    rw [hoff (v i) (z i) rfl] at hcv
    rw [hoff (w i) (w i) rfl, h₃ (p i) (n i)] at hdw
    simp only [quaternionicResidualSplitVector, LinearMap.coe_mk, AddHom.coe_mk,
      Sum.elim_inl, Sum.elim_inr, Pi.single_eq_same, zero_add, add_zero, sub_zero,
      zero_sub] at ha hv hbw hbz hcu hcv hdw
    have ha' : a = 0 := ha.symm
    have hvt : X.val (v i) (u i) = 0 := hv.trans ha'
    have hb' : b = 0 := by linear_combination (hbz - hbw) / 2
    have hc' : c = 0 := by linear_combination -(hcu + hcv) / 2
    have hd' : d = 0 := by simpa only [hvt, neg_zero] using hdw.symm
    have hj := h j
    have hj' := h' j
    rw [ha', hb', show ((0,0) : ℂ × ℂ) = 0 from rfl, map_zero, Pi.zero_apply] at hj
    rw [hc', hd', show ((0,0) : ℂ × ℂ) = 0 from rfl, map_zero, Pi.zero_apply] at hj'
    cases hε : ε j
    · exact ⟨hoff _ _ hε, hoff _ _ hε⟩
    · rw [hoff j (u i) hε, zero_add] at hj
      rw [hoff j (w i) hε, zero_sub, neg_eq_zero] at hj'
      exact ⟨hj, hj'⟩
  apply Subtype.ext
  change X.val = 0
  ext (a | a) ((b | i) | (b | i))
  · cases a with
    | inl a => exact hoff _ _ rfl
    | inr i => exact neg_eq_zero.mp ((h₃ (.inl b) (n i)).symm.trans (hcol i _).2)
  · exact (hcol i _).1
  · cases a with
    | inl a => exact hoff _ _ rfl
    | inr i => exact (h₁ _ _).trans (hcol i _).2
  · exact (hcol i _).2
  · cases a with
    | inl a => exact hoff _ _ rfl
    | inr i => exact (h₂ _ _).trans (hcol i _).1
  · exact (hcol i _).1
  · cases a with
    | inl a => exact hoff _ _ rfl
    | inr i => exact (h₃ _ _).trans ((congrArg Neg.neg (hcol i _).1).trans neg_zero)
  · exact (hcol i _).2

end ClassicalFPP.SectionFive
