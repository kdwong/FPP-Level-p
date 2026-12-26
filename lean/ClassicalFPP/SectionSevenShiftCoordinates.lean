import ClassicalFPP.SectionSevenTransfer
import ClassicalFPP.SectionSixRootGradingSign
import ClassicalFPP.SectionSixCompactDiagonals

/-! Signed coordinate changes on a half-integral row. -/

noncomputable section
open Module ClassicalFPP.SectionSix
open ClassicalFPP.SectionFive (minusculeShift)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionSeven

variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b}
    {w : Fin a → ℤ} {w' : Fin b → ℤ}

def spinCoordinate (w : Fin a → ℤ) (i : Fin a) : ℝ := (w i : ℝ) + 1/2

def originalCoordinate (α : Weight a) : Fin a → ℝ :=
  spinCoordinate (fun i ↦ (α i : ℤ))

theorem originalCoordinate_antitone (ha : Antitone α) : Antitone (originalCoordinate α) := by
  intro i j h
  simp only [originalCoordinate,spinCoordinate, Int.cast_natCast]
  exact add_le_add_left (Nat.cast_le.mpr (ha h)) _

theorem originalCoordinate_pos (α : Weight a) (i : Fin a) : 0 < originalCoordinate α i := by
  unfold originalCoordinate spinCoordinate
  positivity

theorem Neighbor.dominant (hw : Neighbor ε α w) (ha : Antitone α) :
    (∀ i k, i < k → |spinCoordinate w k| ≤ spinCoordinate w i) ∧
    (ε = 1 → ∀ i, 0 ≤ spinCoordinate w i) := by
  rcases hw with ⟨_,h,h₁⟩ | ⟨_,rfl⟩
  · constructor
    · intro i k hik
      obtain ⟨hl,hr⟩ := abs_le.mp (h i k hik)
      have hl' : -(2 * (w i : ℝ) + 1) ≤ 2 * (w k : ℝ) + 1 := by exact_mod_cast hl
      have hr' : 2 * (w k : ℝ) + 1 ≤ 2 * (w i : ℝ) + 1 := by exact_mod_cast hr
      unfold spinCoordinate
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    intro he i
    have h' : 0 ≤ 2 * (w i : ℝ) + 1 := by exact_mod_cast h₁ he i
    unfold spinCoordinate
    linarith
  refine ⟨fun i k hik ↦ ?_, fun _ i ↦ (originalCoordinate_pos α i).le⟩
  change |originalCoordinate α k| ≤ originalCoordinate α i
  rw [abs_of_pos (originalCoordinate_pos α k)]
  exact originalCoordinate_antitone ha hik.le

theorem Neighbor.weight (hw : Neighbor ε α w) :
    ∃ i : CompactRowIndex (Fin ε) (Fin a), ∀ x : Fin a → ℂ,
      (∑ j, (spinCoordinate w j - originalCoordinate α j) • x j) =
        compactRowCartanWeight x i := by
  rcases hw with ⟨⟨i | i,rfl⟩,_⟩ | ⟨rfl,rfl⟩
  · refine ⟨.inr (.inl i), fun x ↦ ?_⟩
    rw [Finset.sum_eq_single i]
    · simp [spinCoordinate,originalCoordinate,minusculeShift,compactRowCartanWeight]
    · intro j _ h
      simp [spinCoordinate,originalCoordinate,minusculeShift,h]
    simp
  · refine ⟨.inr (.inr i), fun x ↦ ?_⟩
    rw [Finset.sum_eq_single i]
    · simp [spinCoordinate,originalCoordinate,minusculeShift,compactRowCartanWeight]
    · intro j _ h
      simp [spinCoordinate,originalCoordinate,minusculeShift,h]
    simp
  exact ⟨.inl 0,fun x ↦ by simp [originalCoordinate,compactRowCartanWeight]⟩

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
  (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))

theorem shift_coordinates (hw : Neighbor ε α w) (hw' : Neighbor δ β w') :
    ∃ (i : CompactRowIndex (Fin ε) (Fin a)) (j : CompactRowIndex (Fin δ) (Fin b)),
      ∀ T : D.h, (shiftedRows e w w' - spinRows e α β) T =
        compactRowCartanWeight (fun k ↦ e (.inl k) T) i -
          compactRowCartanWeight (fun k ↦ e (.inr k) T) j := by
  obtain ⟨i,hi⟩ := hw.weight
  obtain ⟨j,hj⟩ := hw'.weight
  refine ⟨i,compactRowOpposite _ _ j,fun T ↦ ?_⟩
  rw [compactRowCartanWeight_opposite,sub_neg_eq_add, ← hi, ← hj]
  unfold spinRows shiftedRows
  rw [← map_sub,realCoordinateWeightMap_sum,LinearMap.sum_apply,Fintype.sum_sum_type]
  simp only [LinearMap.smul_apply,Pi.sub_apply,Sum.elim_inl,Sum.elim_inr]
  rfl

end ClassicalFPP.SectionSeven
