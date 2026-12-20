import ClassicalFPP.SectionFourTrivialPrescribedPlaneLineStages
import ClassicalFPP.SectionFourTrivialComplementaryParameters

noncomputable section

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

variable {R j b : ℕ}

local notation "J" => Lemma47SplitBlock R j b
local notation:max "line" i:arg => (Sum.inr (Sum.inr i) : J)

/-- Every complementary wall has the actual end, plane-and-line, or
two-line comparison pattern. For a sum wall between two moving
lines the crossing pattern agrees with that of the other sum wall,
and its parameter is still the sum of the two exponents. -/
theorem prescribedWall_cases
    (S : Finset (Fin b)) (m : ℕ) (k : Fin R → ℕ) (t : J → ℂ)
    (r : ComplementaryRootSignature J)
    (hr : r.Valid (prescribedWallMovingBlocks (R := R) (j := j) S)) :
    (∃ p ∈ S, r = .end (line p)) ∨
    (∃ p ∈ S, ∃ (q : Fin R) (s : Bool), r = prescribedPlaneLineRoot q p s) ∨
    ∃ p ∈ S, ∃ (q : Fin j ⊕ Fin b) (s : Bool),
      (.inr p : Fin j ⊕ Fin b) ≠ q ∧
      (∀ u v, r.Crosses u v ↔
        (if s then ComplementaryRootSignature.sumFixed (line p) (.inr q)
          else .difference (line p) (.inr q)).Crosses u v) ∧
      r.activeThreshold m k = 1 ∧ r.activeParameter t =
        if s then t (line p) + t (.inr q) else t (line p) - t (.inr q) := by
  have hmove {u : J} (hu : u ∈ prescribedWallMovingBlocks (R := R) (j := j) S) :
      ∃ p ∈ S, line p = u := Finset.mem_image.mp hu
  cases r with
  | «end» u =>
    obtain ⟨p,hp,rfl⟩ := hmove hr
    exact .inl ⟨p,hp,rfl⟩
  | difference u z =>
    obtain ⟨p,hp,rfl⟩ := hmove hr.1
    cases z with
    | inl q => exact .inr (.inl ⟨p,hp,q,false,rfl⟩)
    | inr q =>
      have hne : (.inr p : Fin j ⊕ Fin b) ≠ q := by
        intro h
        apply hr.2
        rw [← h]
        exact hr.1
      exact .inr (.inr ⟨p,hp,q,false,hne,fun _ _ ↦ Iff.rfl,rfl,rfl⟩)
  | sumFixed u z =>
    obtain ⟨p,hp,rfl⟩ := hmove hr.1
    cases z with
    | inl q => exact .inr (.inl ⟨p,hp,q,true,rfl⟩)
    | inr q =>
      have hne : (.inr p : Fin j ⊕ Fin b) ≠ q := by
        intro h
        apply hr.2
        rw [← h]
        exact hr.1
      exact .inr (.inr ⟨p,hp,q,true,hne,fun _ _ ↦ Iff.rfl,rfl,rfl⟩)
  | sumMoving u z =>
    obtain ⟨p,hp,rfl⟩ := hmove hr.1
    obtain ⟨q,_,rfl⟩ := hmove hr.2.1
    have hne : (.inr p : Fin j ⊕ Fin b) ≠ .inr q := fun h ↦ hr.2.2 (congrArg Sum.inr h)
    exact .inr (.inr ⟨p,hp,.inr q,true,hne,fun _ _ ↦ Iff.rfl,rfl,rfl⟩)

end ClassicalFPP.SectionFour
