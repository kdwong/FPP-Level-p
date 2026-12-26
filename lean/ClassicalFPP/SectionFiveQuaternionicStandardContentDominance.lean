import ClassicalFPP.PositiveRootSubalgebraSigns
import ClassicalFPP.SectionFiveQuaternionicContentCompactDominance
import ClassicalFPP.SectionFiveQuaternionicFactorRegular

/-! Dominance of the content grading for the fixed compact positive roots. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups

namespace ClassicalFPP.SectionFive

theorem minusculeStandardPositive_dominates_antitone
    (r : ℕ) (a : Fin r → ℝ) (ha : Antitone a) (hp : ∀ i, 0 ≤ a i)
    (γ : (minusculeCartan (I := Fin r)).root)
    (hγ : 0 < (γ.1 (minusculeStandardPositiveElement r)).re) :
    0 ≤ (γ.1 (symplecticDiagonalParameter a)).re := by
  classical
  cases r with
  | zero =>
    simp [minusculeStandardPositiveElement] at hγ
  | succ n =>
    let h := minusculeCartan (I := Fin (n + 1))
    let H₀ := minusculeStandardPositiveElement (n + 1)
    obtain ⟨b, s, H, hcoord, hbase, _, hpositive⟩ :=
      exists_minusculePositiveAlgebra n
    have heq : positiveRootSubalgebra h H = positiveRootSubalgebra h H₀ :=
      hpositive.symm.trans (chosenMinusculeStandardPositiveElement_positiveAlgebra n)
    have hsign := (positiveRootSubalgebra_root_signs_of_eq h H H₀ heq γ).mpr hγ
    have hpos : b.IsPos γ := (hbase γ).mpr hsign
    have hsimple (i : b.support) :
        0 ≤ (i.val.val (symplecticDiagonalParameter a)).re := by
      change 0 ≤ ((IsKilling.rootSystem h).root i (symplecticDiagonalParameter a)).re
      rw [hcoord i]
      exact minusculeSimpleWeight_nonnegative_of_antitone a ha hp (s i)
    exact hpos.induction_on_add
      (p := fun γ : h.root ↦
        0 ≤ ((IsKilling.rootSystem h).root γ (symplecticDiagonalParameter a)).re)
      (fun i hi ↦ hsimple ⟨i, hi⟩)
      (by
        intro i j k hk hi hj
        rw [hk, LinearMap.add_apply, Complex.add_re]
        exact add_nonneg hi (hsimple ⟨j, hj⟩))

variable {p q : ℕ} {α : Weight p} {β : Weight q}

theorem quaternionicContent_left_standard_positive_dominance
    (hα : Antitone α) (hβ : Antitone β)
    (γ : (minusculeCartan (I := Fin p)).root)
    (hγ : 0 < (γ.1 (minusculeStandardPositiveElement p)).re) :
    0 ≤ (γ.1 (symplecticDiagonalParameter
      (fun i : Fin p ↦ quaternionicContentCoordinates α β (.inl i)))).re :=
  minusculeStandardPositive_dominates_antitone p _
    (quaternionicContentCoordinates_antitone_left hα hβ)
    (fun i ↦ (quaternionicContentCoordinates_pos hα hβ (.inl i)).le) γ hγ

theorem quaternionicContent_right_standard_positive_dominance
    (hα : Antitone α) (hβ : Antitone β)
    (γ : (minusculeCartan (I := Fin q)).root)
    (hγ : 0 < (γ.1 (minusculeStandardPositiveElement q)).re) :
    0 ≤ (γ.1 (symplecticDiagonalParameter
      (fun i : Fin q ↦ quaternionicContentCoordinates α β (.inr i)))).re :=
  minusculeStandardPositive_dominates_antitone q _
    (quaternionicContentCoordinates_antitone_right hα hβ)
    (fun i ↦ (quaternionicContentCoordinates_pos hα hβ (.inr i)).le) γ hγ

end ClassicalFPP.SectionFive
