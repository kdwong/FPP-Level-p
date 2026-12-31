import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFixedFace

/-! The constant compact stabilizer of the zero exponents along the ray. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionSeven.SignedOrder
variable {r m : ℕ} {l : Fin r → ℕ} {x y : Fin r → ℝ} {h : ℝ} {a b d : Grade r}
local notation "I₀" => moving l x h
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "par" => SignedOrder.line x (I₀)


theorem face_eq (x : Fin r → ℝ) (a : Grade r) (p q : Spaces r) :
    eigenvalue (face x a) p = eigenvalue (face x a) q ↔
    p = q ∨ eigenvalue x p = 0 ∧ eigenvalue x q = 0 := by
  rw [face_value,face_value]
  have z (i : Spaces r) (hi : eigenvalue x i ≠ 0) : eigenvalue a.val i ≠ 0 := by
    intro e
    have he := grade_injective a (show eigenvalue a.val i = eigenvalue a.val none from e)
    exact hi (congrArg (eigenvalue x) he)
  constructor
  · split
    · rename_i hp
      split
      · rename_i hq
        exact fun _ ↦ Or.inr ⟨hp,hq⟩
      rename_i hq
      exact fun e ↦ (z _ hq e.symm).elim
    rename_i hp
    split
    · exact fun e ↦ (z _ hp e).elim
    exact fun e ↦ Or.inl (grade_injective a e)
  rintro (rfl|⟨hp,hq⟩)
  · rfl
  rw [if_pos hp,if_pos hq]

theorem face_fixed (P : Planes m l x h) (t : Ray) (a d : Grade r) (p q : Spaces r) :
    eigenvalue (face x a) p = eigenvalue (face x a) q ↔
    eigenvalue (face (par t) d) p = eigenvalue (face (par t) d) q := by
  rw [face_eq,face_eq,zero_constant P t,zero_constant P t]

theorem Dominant.face {y : Fin r → ℝ} (H : Dominant y d) :
    Dominant (SignedOrder.face y d) d := by
  intro p q e
  have h₁ := H p q e
  have h₂ : (w y p = 0 → w y q ≠ 0 → 0 < w d.val q) := by
    intro hp hq
    by_contra! h
    have l := h.lt_of_ne (fun h' ↦ hq (congrArg (eigenvalue y)
      (grade_injective d (show eigenvalue d.val (some q) = eigenvalue d.val none from h'))))
    have hs := H.relative (some q) none l
    change w y q ≤ 0 at hs
    exact hq (le_antisymm hs (hp ▸ h₁))
  have h₃ : (w y q = 0 → w y p ≠ 0 → w d.val p < 0) := by
    intro hq hp
    by_contra! h
    have l := h.lt_of_ne (fun h' ↦ hp (congrArg (eigenvalue y)
      (grade_injective d (show eigenvalue d.val (some p) = eigenvalue d.val none from h'.symm))))
    have hs := H.relative none (some p) l
    exact hp (le_antisymm (hq ▸ h₁) hs)
  change eigenvalue (SignedOrder.face y d) (some p) ≤ eigenvalue (SignedOrder.face y d) (some q)
  rw [face_value,face_value]
  change (if w y p = 0 then 0 else w d.val p) ≤ (if w y q = 0 then 0 else w d.val q)
  split <;> split
  · exact le_rfl
  · exact (h₂ (by assumption) (by assumption)).le
  · exact (h₃ (by assumption) (by assumption)).le
  · exact e.le


theorem Sorts.zero {t : Ray} (H : Sorts x (I₀) t d a) (P : Planes m l x h)
    (p q : Spaces r) (hpq : eigenvalue (face x a) p = eigenvalue (face x a) q) :
    eigenvalue d.val p < eigenvalue d.val q ↔ eigenvalue a.val p < eigenvalue a.val q := by
  rcases (face_eq x a p q).mp hpq with rfl|⟨hp,hq⟩
  · simp
  have hxy (u v : Fin r ⊕ Fin r) (hu : w x u = 0) (hv : w x v = 0) :
      w d.val u < w d.val v ↔ w a.val u < w a.val v := by
    have ne (e : w d.val u < w d.val v) : u ≠ v := by rintro rfl; exact lt_irrefl _ e
    have hu' : w (par t) u = 0 := (zero_constant P t (some u)).mpr hu
    have hv' : w (par t) v = 0 := (zero_constant P t (some v)).mpr hv
    constructor
    · intro e
      rcases lt_or_eq_of_le (le_of_not_gt (fun c ↦
        (H u v ⟨e,c⟩).2.ne (hu'.trans hv'.symm))) with h'|h'
      · exact h'
      exact (ne e (a.property h')).elim
    · intro e
      exact (le_of_not_gt (fun c ↦ (H v u ⟨c,e⟩).2.ne (hv'.trans hu'.symm))).lt_of_ne
        (fun e' ↦ e.ne (congrArg (w a.val) (d.property e')))
  have hop (i : Fin r ⊕ Fin r) : ∃ k, ∀ y : Fin r → ℝ, w y k = -w y i := by
    rcases i with i|i
    · exact ⟨.inr i,by simp⟩
    exact ⟨.inl i,by simp⟩
  rcases p with _|p <;> rcases q with _|q
  · simp
  · obtain ⟨k,hk⟩ := hop q
    have e := hxy k q (by rw [hk,show w x q = 0 from hq,neg_zero]) hq
    rw [hk,hk] at e
    change 0 < w d.val q ↔ 0 < w a.val q
    exact (show 0 < w d.val q ↔ -w d.val q < w d.val q by constructor <;> intro <;> linarith).trans
      (e.trans (by constructor <;> intro <;> linarith))
  · obtain ⟨k,hk⟩ := hop p
    have e := hxy p k hp (by rw [hk,show w x p = 0 from hp,neg_zero])
    rw [hk,hk] at e
    change w d.val p < 0 ↔ w a.val p < 0
    exact (show w d.val p < 0 ↔ w d.val p < -w d.val p by constructor <;> intro <;> linarith).trans
      (e.trans (by constructor <;> intro <;> linarith))
  · exact hxy p q hp hq

#print axioms Dominant.face
#print axioms Sorts.zero
end ClassicalFPP.SectionSeven.SignedOrder
