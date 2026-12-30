import AlgebraicFPP.UnitaryDeterminantTransfer

/-! Evaluation and both compact commutators for a single determinant. -/
noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryDeterminant
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {R : Type} [CommRing R] [Algebra ℂ R]
  {B P Q : Fin n → Fin n → Module.End ℂ V}

theorem Relations.columns (h : Relations B P Q)
    (ι : R →ₐ[ℂ] Module.End ℂ V) (M : Matrix (Fin n) (Fin n) R)
    (he : ∀ i j, ι (M i j) = B i j) :
    Columns ι M (fun i j ↦ -P i j) ∧ Columns ι Mᵀ (fun i j ↦ Q j i) := by
  constructor
  · intro i j k l
    rw [he,he,neg_lie,h.right]
    split <;> simp
  intro i j k l
  simp only [transpose_apply,he,h.left]

/-- Evaluation of the determinant in any specified commutative
algebra of lowering operators. -/
theorem Relations.det_evaluation (h : Relations B P Q)
    (ι : R →ₐ[ℂ] Module.End ℂ V) (M : Matrix (Fin n) (Fin n) R)
    (he : ∀ i j, ι (M i j) = B i j) {a : ℂ} {v : V} (hp : Scalar P a v)
    (f : V →ₗ[ℂ] ℂ) (x : Fin n → ℂ)
    (hf : ∀ i j, i ≤ j → ∀ w, f ((B i j + P i j) w) =
      if i = j then (x i + ((n - (i.val + 1) : ℕ) : ℂ) + a) * f w else 0) :
    f (ι M.det v) = (∏ i, x i) * f v := by
  refine evaluate (h.columns ι M he).1 hp.neg ?_
  intro i j hij w
  have e := hf i j hij w
  rw [LinearMap.add_apply,map_add] at e
  rw [he,LinearMap.neg_apply,map_neg,sub_neg_eq_add,← e,add_comm (f (B i j w)),neg_add_cancel_left]

/-- A determinant has weight one for simultaneous column
operations. Every off-diagonal operation annihilates it. -/
theorem Columns.commutator {ι : R →ₐ[ℂ] Module.End ℂ V} {M : Matrix (Fin n) (Fin n) R}
    {T : Fin n → Fin n → Module.End ℂ V} (h : Columns ι M T) (i j : Fin n) :
    ⁅T i j,ι M.det⁆ = if i = j then ι M.det else 0 := by
  rw [column ι M (T i j) i (fun a ↦ M a j) (h i j)]
  by_cases hij : i = j
  · subst j
    have hu : M.updateCol i (fun a ↦ M a i) = M := by
      ext a b
      by_cases hb : b = i <;> simp [hb]
    rw [if_pos rfl,hu]
  rw [if_neg hij,det_updateCol_eq_zero (Ne.symm hij),map_zero]

theorem Relations.det_brackets (h : Relations B P Q)
    (ι : R →ₐ[ℂ] Module.End ℂ V) (M : Matrix (Fin n) (Fin n) R)
    (he : ∀ i j, ι (M i j) = B i j) :
    (∀ i j, ⁅P i j,ι M.det⁆ = if i = j then -ι M.det else 0) ∧
    (∀ i j, ⁅Q i j,ι M.det⁆ = if i = j then ι M.det else 0) := by
  obtain ⟨hc,hr⟩ := h.columns ι M he
  constructor
  · intro i j
    have e := hc.commutator i j
    rw [neg_lie] at e
    have e' := congrArg Neg.neg e
    rw [neg_neg] at e'
    rw [e']
    split <;> simp
  intro i j
  simpa only [det_transpose,eq_comm] using hr.commutator j i

end UnitaryDeterminant

end ClassicalFPP
