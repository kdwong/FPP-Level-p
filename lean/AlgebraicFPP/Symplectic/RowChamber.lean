import AlgebraicFPP.Symplectic.QuaternionicAxes

/-! A regular grading retained under all ordered selections of symplectic axes. -/

noncomputable section
set_option autoImplicit false
namespace ClassicalFPP.SectionFive.LowerAxes

variable {p q r t : ℕ} {b : Bool} {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q}

structure PositiveRows (a : Fin p ⊕ Fin q → ℝ) : Prop where
  left : StrictAnti (fun i ↦ a (.inl i))
  right : StrictAnti (fun i ↦ a (.inr i))
  pos : ∀ i, 0 < a i

theorem PositiveRows.select {a : Fin p ⊕ Fin q → ℝ} (h : PositiveRows a)
    (he : RowAxes b e) : PositiveRows (a ∘ e) := by
  refine ⟨?_,?_,fun i ↦ h.pos (e i)⟩
  · cases b
    · simp only [RowAxes,Bool.false_eq_true,↓reduceIte] at he
      obtain ⟨u,v,hu,hv,rfl⟩ := he
      exact fun _ _ hlt ↦ h.left (hu hlt)
    · simp only [RowAxes,↓reduceIte] at he
      obtain ⟨u,v,hu,hv,rfl⟩ := he
      exact fun _ _ hlt ↦ h.right (hu hlt)
  · cases b
    · simp only [RowAxes,Bool.false_eq_true,↓reduceIte] at he
      obtain ⟨u,v,hu,hv,rfl⟩ := he
      exact fun _ _ hlt ↦ h.right (hv hlt)
    · simp only [RowAxes,↓reduceIte] at he
      obtain ⟨u,v,hu,hv,rfl⟩ := he
      exact fun _ _ hlt ↦ h.left (hv hlt)

theorem exists_positive_rows (p q : ℕ) : ∃ a : Fin p ⊕ Fin q → ℝ, PositiveRows a := by
  let v (r : ℕ) (i : Fin r) := (r : ℝ) - i.val
  have hv (r : ℕ) : StrictAnti (v r) :=
    fun _ _ h ↦ sub_lt_sub_left (Nat.cast_lt.mpr (Fin.lt_def.mp h)) _
  have hp (r : ℕ) (i : Fin r) : 0 < v r i :=
    sub_pos.mpr (Nat.cast_lt.mpr i.isLt)
  exact ⟨Sum.elim (v p) (v q),hv p,hv q,fun i ↦ by
    cases i with
    | inl i => exact hp p i
    | inr i => exact hp q i⟩

end ClassicalFPP.SectionFive.LowerAxes
