import ClassicalFPP.SectionFourSplitFlagCrossings

/-! Single-wall decomposition for the signed orders of Lemma 7.1. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2300

namespace ClassicalFPP.SectionSeven.SignedOrder
open ClassicalFPP.SectionFour

variable {c : ℕ}
local notation "Idx" => Fin c ⊕ Fin c
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "ax" => (Sum.elim id id : Idx → Fin c)

/-- A grading for which the signed diagonal entries are distinct. -/
abbrev Grade (n : ℕ) :=
  {z : Fin n → ℝ // Function.Injective (w z)}

def Crosses (a b : Grade c) (p q : Idx) : Prop :=
  w a.val p < w a.val q ∧ w b.val q < w b.val p

/-- The signs that change involve just one set of axes. The case
with no change allows two gradings of the same chamber. -/
def Adjacent (a b : Grade c) : Prop :=
  ∀ p q r s, Crosses a b p q → Crosses a b r s →
    ∀ k, (k = ax p ∨ k = ax q) ↔ (k = ax r ∨ k = ax s)

def Respects (H : Idx → Idx → Prop) (a b : Grade c) : Prop :=
  ∀ p q, Crosses a b p q → H p q

theorem Crosses.split {a b : Grade c} {p q : Idx} (h : Crosses a b p q)
    (u : Grade c) : Crosses a u p q ∨ Crosses u b p q := by
  rcases lt_or_gt_of_ne (u.property.ne (fun e ↦ h.1.ne (congrArg (w a.val) e))) with e|e
  · exact Or.inr ⟨e,h.2⟩
  · exact Or.inl ⟨h.1,e⟩

theorem Respects.trans {H : Idx → Idx → Prop} {a b u : Grade c}
    (h : Respects H a u) (h' : Respects H u b) : Respects H a b := by
  intro p q e
  exact (e.split u).elim (h p q) (h' p q)

/-- A reduced succession of single walls suffices for every
composition law defined on forward crossings. -/
theorem along_walls (H : Idx → Idx → Prop) (R : Grade c → Grade c → Prop)
    (single : ∀ a b, Respects H a b → Adjacent a b → R a b)
    (join : ∀ a u b, Respects H a u → Respects H u b → R a u → R u b → R a b)
    (a b : Grade c) (hab : Respects H a b) : R a b := by
  obtain ⟨z,hz,hw⟩ := exists_fineSplitFlag_endpoint_with_single_wall
    a.val b.val a.property b.property
  have hinj := signedFlag_injective_of_same_order b.property (fun p q ↦ (hz p q).symm)
  obtain ⟨l,t,ht⟩ := signedFlagWall_ordered_parameters a.val z
  obtain ⟨s,hs,h₀,h₁,hgap⟩ := signedFlagWall_chambers a.val z a.property hinj t ht
  let row (u : ℝ) := (1-u) • a.val + u • z
  let f (i : Fin (l+1)) : Grade c := ⟨row (s i),(hs i).2⟩
  have wall (i : Fin l) (p q : Idx) (h : Crosses (f i.castSucc) (f i.succ) p q) :
      w (row (t i)) p = w (row (t i)) q := by
    rcases lt_trichotomy (w (row (t i)) p) (w (row (t i)) q) with e|e|e
    · exact False.elim (h.2.not_ge ((hgap i).2.2 p q e).2.le)
    · exact e
    · exact False.elim (h.1.not_ge ((hgap i).2.2 q p e).1.le)
  have hf (i : Fin l) : Respects H (f i.castSucc) (f i.succ) := by
    intro p q h
    have ht' := ((ht (t i)).mp ⟨i,rfl⟩).1
    have hl := signedFlagWall_order_on_both_sides a.val z p q ht'
      (hgap i).1 (hgap i).2.1 (wall i p q h)
    have hr := signedFlagWall_order_on_both_sides a.val z q p ht'
      (hgap i).1 (hgap i).2.1 (wall i p q h).symm
    exact hab p q ⟨hl.1.mp h.1,(hz q p).mp (hr.2.mp h.2)⟩
  have step (i : Fin l) : R (f i.castSucc) (f i.succ) := by
    apply single _ _ (hf i)
    intro p q r u h e
    exact hw (t i) p q r u (fun k ↦ h.1.ne (congrArg (w (f i.castSucc).val) k))
      (fun k ↦ e.1.ne (congrArg (w (f i.castSucc).val) k)) (wall i p q h) (wall i r u e)
  have same (u v : Grade c) (h : ∀ p q, w u.val p < w u.val q ↔ w v.val p < w v.val q) :
      Respects H u v ∧ R u v := by
    have no (p q) (e : Crosses u v p q) : False := e.2.not_ge ((h p q).mp e.1).le
    have hr : Respects H u v := fun p q e ↦ (no p q e).elim
    exact ⟨hr,single u v hr (fun p q _ _ e ↦ (no p q e).elim)⟩
  have init := same a (f 0) (fun p q ↦ (h₀ p q).symm)
  have last := same (f (Fin.last l)) b (fun p q ↦ (h₁ p q).trans (hz p q))
  have all (i : Fin (l+1)) : Respects H a (f i) ∧ R a (f i) := by
    induction i using Fin.induction with
    | zero => exact init
    | succ i ih => exact ⟨ih.1.trans (hf i),join _ _ _ ih.1 (hf i) ih.2 (step i)⟩
  exact join _ _ _ (all _).1 last.1 (all _).2 last.2

end ClassicalFPP.SectionSeven.SignedOrder
