import ClassicalFPP.SplitSymplecticEndNilpotent

noncomputable section

open Matrix
open scoped BigOperators Matrix

namespace ClassicalFPP.SplitSymplecticEnd

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "V" => I ⊕ I → ℂ
local notation "M" => Matrix (I ⊕ I) (I ⊕ I) ℂ
local notation "sp" => LieAlgebra.Symplectic.sp I ℂ

attribute [local instance 100] LieRing.ofAssociativeRing

def endActiveVector (i : I) : V := Pi.single (.inl i) 1

private theorem J_endActiveVector (i : I) :
    J I ℂ *ᵥ endActiveVector i = Pi.single (.inr i) 1 := by
  funext j
  cases j <;> simp [J, endActiveVector, Matrix.mulVec, dotProduct, Matrix.one_apply,
    Pi.single_apply, mul_ite]

private theorem J_endOppositeVector (i : I) :
    J I ℂ *ᵥ Pi.single (.inr i) 1 = -endActiveVector i := by
  rw [← J_endActiveVector, Matrix.mulVec_mulVec, J_squared, Matrix.neg_mulVec, Matrix.one_mulVec]

omit [Fintype I] in
private theorem endLine_eq_basis (i : I) :
    endLine i = endActiveVector i + Pi.single (.inr i) 1 := by
  funext j
  cases j <;> simp [endLine, endActiveVector, Pi.single_apply]

theorem endNilpotentLinear_active (i : I) (u : endPerp i) :
    endNilpotentLinear i u.val *ᵥ endActiveVector i =
      u.val + u.val (.inl i) • endLine i := by
  rw [endNilpotentLinear_mulVec, J_endActiveVector]
  simp [dotProduct, Pi.single_apply, mul_ite, (endPerp_iff i u.val).mp u.property, endLine]

/-- The complementary Levi block of the parametrized nilpotent matrices vanishes. -/
theorem endNilpotentLinear_residual (i : I) (u : V) :
    (endNilpotentLinear i u).submatrix (residualIndex i) (residualIndex i) = 0 := by
  apply Matrix.ext
  intro a b
  rcases a with a | a <;> rcases b with b | b <;>
    simp [endNilpotentLinear, Matrix.submatrix_apply, residualIndex, Matrix.mul_apply,
      vecMulVec_apply, endLine, J, Matrix.one_apply, a.property, b.property]

omit [Fintype I] [DecidableEq I] in
private theorem exists_residualIndex (i : I) (p : I ⊕ I)
    (hp : p ≠ .inl i) (hm : p ≠ .inr i) :
    ∃ q, residualIndex i q = p := by
  rcases p with p | p
  · exact ⟨.inl ⟨p, fun h => hp (congrArg Sum.inl h)⟩, rfl⟩
  · exact ⟨.inr ⟨p, fun h => hm (congrArg Sum.inr h)⟩, rfl⟩

private theorem zero_of_active_and_residual (i : I) (a : M) (ha : a ∈ sp)
    (he : a *ᵥ endActiveVector i = 0) (hl : a *ᵥ endLine i = 0)
    (hr : a.submatrix (residualIndex i) (residualIndex i) = 0) : a = 0 := by
  have hm : a *ᵥ Pi.single (.inr i) 1 = 0 := by
    simpa only [endLine_eq_basis, Matrix.mulVec_add, he, zero_add] using hl
  change a ∈ skewAdjointMatricesSubmodule (J I ℂ) at ha
  rw [mem_skewAdjointMatricesSubmodule] at ha
  change a.transpose * J I ℂ = J I ℂ * -a at ha
  have htm : a.transpose *ᵥ Pi.single (.inr i) 1 = 0 := by
    have h := congrArg (fun b : M => b *ᵥ endActiveVector i) ha
    simpa only [← Matrix.mulVec_mulVec, J_endActiveVector, Matrix.neg_mulVec,
      he, neg_zero, Matrix.mulVec_zero] using h
  have htp : a.transpose *ᵥ endActiveVector i = 0 := by
    have h := congrArg (fun b : M => b *ᵥ Pi.single (.inr i) 1) ha
    have h' : -(a.transpose *ᵥ endActiveVector i) = 0 := by
      simpa only [← Matrix.mulVec_mulVec, J_endOppositeVector, Matrix.mulVec_neg,
        Matrix.neg_mulVec, hm, neg_zero, Matrix.mulVec_zero] using h
    exact neg_eq_zero.mp h'
  have cp (j) : a j (.inl i) = 0 := by
    simpa [endActiveVector, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite] using congrFun he j
  have cm (j) : a j (.inr i) = 0 := by
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite] using congrFun hm j
  have rp (j) : a (.inl i) j = 0 := by
    simpa [endActiveVector, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite] using congrFun htp j
  have rm (j) : a (.inr i) j = 0 := by
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite] using congrFun htm j
  apply Matrix.ext
  intro p q
  by_cases hp : p = .inl i
  · subst p; exact rp q
  by_cases hm : p = .inr i
  · subst p; exact rm q
  by_cases hq : q = .inl i
  · subst q; exact cp p
  by_cases hn : q = .inr i
  · subst q; exact cm p
  obtain ⟨p, rfl⟩ := exists_residualIndex i p hp hm
  obtain ⟨q, rfl⟩ := exists_residualIndex i q hq hn
  exact congrArg (fun b => b p q) hr

/-- A symplectic matrix annihilating the active line has image in its symplectic orthogonal. -/
theorem endPerp_of_kills_line (i : I) (a : M) (ha : a ∈ sp)
    (hl : a *ᵥ endLine i = 0) (v : V) : a *ᵥ v ∈ endPerp i := by
  change a ∈ skewAdjointMatricesSubmodule (J I ℂ) at ha
  rw [mem_skewAdjointMatricesSubmodule] at ha
  change a.transpose * J I ℂ = J I ℂ * -a at ha
  have ht : a.transpose *ᵥ (J I ℂ *ᵥ endLine i) = 0 := by
    have h := congrArg (fun b : M => b *ᵥ endLine i) ha
    simpa only [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, hl, neg_zero, Matrix.mulVec_zero] using h
  have hz : dotProduct (a *ᵥ v) (J I ℂ *ᵥ endLine i) = 0 := by
    rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, ht, dotProduct_zero]
  rw [endLine_symplectic_pair] at hz
  exact (endPerp_iff i _).mpr (sub_eq_zero.mp hz)

/-- The full kernel of the active-line and complementary-Levi actions is
the explicitly parametrized nilpotent subspace in Lemma 4.8. -/
theorem endNilpotentSpace_iff (i : I) (a : M) :
    a ∈ endNilpotentSpace i ↔ a ∈ sp ∧ a *ᵥ endLine i = 0 ∧
      a.submatrix (residualIndex i) (residualIndex i) = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨endNilpotentLinear_mem_symplectic i u.val, endNilpotentLinear_kills_line i u,
      endNilpotentLinear_residual i u.val⟩
  · rintro ⟨ha, hl, hr⟩
    let w := a *ᵥ endActiveVector i
    have hw : w ∈ endPerp i := endPerp_of_kills_line i a ha hl _
    let u : endPerp i := ⟨w - (w (.inl i) / 2) • endLine i,
      (endPerp i).sub_mem hw ((endPerp i).smul_mem _ (endLineInPerp i).property)⟩
    have hc : u.val (.inl i) = w (.inl i) / 2 := by
      simp only [u, Pi.sub_apply, Pi.smul_apply, endLine, Sum.elim_inl, Pi.single_eq_same, smul_eq_mul]
      ring
    have hu : endNilpotentLinear i u.val *ᵥ endActiveVector i = w := by
      rw [endNilpotentLinear_active, hc]
      exact sub_add_cancel _ _
    have hz : a - endNilpotentLinear i u.val = 0 := by
      apply zero_of_active_and_residual i _ ((sp).sub_mem ha (endNilpotentLinear_mem_symplectic i u.val))
      · rw [Matrix.sub_mulVec, hu, sub_self]
      · rw [Matrix.sub_mulVec, hl, endNilpotentLinear_kills_line, sub_self]
      · simp only [Matrix.submatrix_sub, Pi.sub_apply, hr, endNilpotentLinear_residual, sub_self]
    exact ⟨u, (sub_eq_zero.mp hz).symm⟩

end ClassicalFPP.SplitSymplecticEnd
