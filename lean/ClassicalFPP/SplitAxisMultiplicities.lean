import ClassicalFPP.RealSplitCentralizer

/-! The positive joint eigenspaces of the actual central real split subspace. -/

noncomputable section
open Matrix
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

/-- The first original axis representing a joint split eigenspace. -/
def centralSplitAxisRepresentative (q : Fin (n - s)) : Fin n :=
  ⟨q.val, lt_of_lt_of_le q.isLt (Nat.sub_le n s)⟩

theorem centralSplitAxis_eq_iff (q : Fin (n - s)) (i : Fin n) :
    centralSplitAxis s hs i = q ↔
      i = centralSplitAxisRepresentative s q ∨
        (q.val < s ∧ i = (centralSplitAxisRepresentative s q).rev) := by
  have hi := i.isLt
  have hq := q.isLt
  simp only [centralSplitAxis, centralSplitAxisRepresentative, Fin.ext_iff]
  split_ifs <;> simp only [Fin.val_mk, Fin.val_rev] <;> omega

theorem centralSplitAxis_fiber_finset (q : Fin (n - s)) :
    Finset.univ.filter (fun i ↦ centralSplitAxis s hs i = q) =
      if q.val < s then
        {centralSplitAxisRepresentative s q, (centralSplitAxisRepresentative s q).rev}
      else {centralSplitAxisRepresentative s q} := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, centralSplitAxis_eq_iff]
  split_ifs with hq <;> simp [hq, eq_comm]

/-- There are exactly s two-dimensional positive joint eigenspaces;
all remaining positive joint eigenspaces are one-dimensional. -/
theorem centralSplitAxis_fiber_card (q : Fin (n - s)) :
    Fintype.card {i : Fin n // centralSplitAxis s hs i = q} =
      if q.val < s then 2 else 1 := by
  rw [Fintype.card_subtype, centralSplitAxis_fiber_finset]
  split_ifs with hq
  · have hn : centralSplitAxisRepresentative s q ≠
        (centralSplitAxisRepresentative s q).rev := by
      intro he
      have hv := congrArg Fin.val he
      simp only [centralSplitAxisRepresentative, Fin.val_mk, Fin.val_rev] at hv
      omega
    simp [hn, Ne.symm hn]
  · simp

/-- A signed split block has the same axes as its unsigned block.
The sign distinguishes which half of the symplectic coordinates is
used. -/
def centralSignedSplitAxisFibreEquiv (q : Fin (n - s) ⊕ Fin (n - s)) :
    {i : Fin n ⊕ Fin n //
      Sum.map (centralSplitAxis s hs) (centralSplitAxis s hs) i = q} ≃
      {i : Fin n // centralSplitAxis s hs i = Sum.elim id id q} := by
  cases q with
  | inl q =>
    apply Equiv.symm
    refine Equiv.ofBijective (fun i ↦ ⟨Sum.inl i.val, congrArg Sum.inl i.property⟩) ⟨?_, ?_⟩
    · intro i j h
      exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
    · rintro ⟨i | i, hi⟩
      · exact ⟨⟨i, Sum.inl.inj hi⟩, Subtype.ext rfl⟩
      · cases hi
  | inr q =>
    apply Equiv.symm
    refine Equiv.ofBijective (fun i ↦ ⟨Sum.inr i.val, congrArg Sum.inr i.property⟩) ⟨?_, ?_⟩
    · intro i j h
      exact Subtype.ext (Sum.inr.inj (congrArg Subtype.val h))
    · rintro ⟨i | i, hi⟩
      · cases hi
      · exact ⟨⟨i, Sum.inr.inj hi⟩, Subtype.ext rfl⟩

theorem centralSignedSplitAxis_fibre_card (q : Fin (n - s) ⊕ Fin (n - s)) :
    Fintype.card {i : Fin n ⊕ Fin n //
      Sum.map (centralSplitAxis s hs) (centralSplitAxis s hs) i = q} =
      if (Sum.elim id id q).val < s then 2 else 1 :=
  (Fintype.card_congr (centralSignedSplitAxisFibreEquiv s hs q)).trans
    (centralSplitAxis_fiber_card s hs (Sum.elim id id q))

/-- The trace of the actual diagonal action on a positive joint
eigenspace is twice its split coordinate for a paired axis and once
its split coordinate for an unpaired axis. -/
theorem centralSplitAxis_trace (q : Fin (n - s)) (d : centralSplitFunctions s hs) :
    Matrix.trace (Matrix.diagonal
      (fun i : {i : Fin n // centralSplitAxis s hs i = q} ↦ d.val i.val)) =
      (if q.val < s then (2 : ℝ) else 1) * d.val (centralSplitAxisRepresentative s q) := by
  have hrep : centralSplitAxis s hs (centralSplitAxisRepresentative s q) = q := by
    apply (centralSplitAxis_eq_iff s hs q _).mpr
    exact Or.inl rfl
  have hconst (i : {i : Fin n // centralSplitAxis s hs i = q}) :
      d.val i.val = d.val (centralSplitAxisRepresentative s q) :=
    centralSplitFunction_eq_of_axis_eq s hs d _ _ (i.property.trans hrep.symm)
  simp only [Matrix.trace_diagonal, hconst, Finset.sum_const, Finset.card_univ,
    centralSplitAxis_fiber_card]
  split_ifs <;> simp [nsmul_eq_mul]

end ClassicalFPP.SectionFour
