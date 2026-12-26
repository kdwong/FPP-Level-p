import ClassicalFPP.SectionFiveQuaternionicContentOrder
import ClassicalFPP.SectionFiveMinusculeBase

/-! Compact simple-root dominance of the quaternionic content grading. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups

namespace ClassicalFPP.SectionFive

theorem minusculeSimpleWeight_nonnegative_of_antitone
    {r : ℕ} (a : Fin r → ℝ) (ha : Antitone a) (hp : ∀ i, 0 ≤ a i)
    (i : Fin r) :
    0 ≤ (minusculeSimpleWeight i (symplecticDiagonalParameter a)).re := by
  have hc (j : Fin r) :
      minusculeCartanCoordinate j (symplecticDiagonalParameter a) = (a j : ℂ) := by
    simp [minusculeCartanCoordinate_apply, symplecticDiagonalParameter,
      ClassicalFPP.SectionFour.symplecticLevi,
      ClassicalFPP.SectionFour.symplecticLeviMatrix, Matrix.fromBlocks]
  by_cases hi : i.val + 1 < r
  · simp only [minusculeSimpleWeight, hi, if_true, LinearMap.sub_apply,
      hc, Complex.sub_re, Complex.ofReal_re]
    exact sub_nonneg.mpr (ha (Order.le_succ i))
  · simp only [minusculeSimpleWeight, hi, if_false, LinearMap.smul_apply, hc]
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    norm_num
    exact hp i

/-- The standard type C simple roots are nonnegative on every nonnegative,
antitone diagonal parameter, and so are all roots positive for that base. -/
theorem exists_minuscule_dominant_base_of_antitone
    {r : ℕ} (a : Fin r → ℝ) (ha : Antitone a) (hp : ∀ i, 0 ≤ a i) :
    ∃ (b : (IsKilling.rootSystem (minusculeCartan (I := Fin r))).Base)
      (s : b.support ≃ Fin r),
      (∀ i : b.support,
        (IsKilling.rootSystem (minusculeCartan (I := Fin r))).root i =
          minusculeSimpleWeight (s i)) ∧
      ∀ γ : (minusculeCartan (I := Fin r)).root,
        b.IsPos γ → 0 ≤ (γ.1 (symplecticDiagonalParameter a)).re := by
  classical
  obtain ⟨b, s, _, hcoord⟩ := exists_minusculeBase (r := r)
  let H := symplecticDiagonalParameter a
  have hsimple (i : b.support) : 0 ≤ (i.val.val H).re := by
    change 0 ≤ ((IsKilling.rootSystem (minusculeCartan (I := Fin r))).root i H).re
    rw [hcoord i]
    exact minusculeSimpleWeight_nonnegative_of_antitone a ha hp (s i)
  refine ⟨b, s, hcoord, ?_⟩
  intro γ hγ
  exact hγ.induction_on_add
    (p := fun γ : (minusculeCartan (I := Fin r)).root ↦
      0 ≤ ((IsKilling.rootSystem (minusculeCartan (I := Fin r))).root γ H).re)
    (fun i hi ↦ hsimple ⟨i, hi⟩)
    (by
      intro i j k hk hi hj
      rw [hk, LinearMap.add_apply, Complex.add_re]
      exact add_nonneg hi (hsimple ⟨j, hj⟩))

variable {p q : ℕ} {α : Weight p} {β : Weight q}

theorem quaternionicContent_left_simple_nonnegative
    (hα : Antitone α) (hβ : Antitone β) (i : Fin p) :
    0 ≤ (minusculeSimpleWeight i
      (symplecticDiagonalParameter
        (fun j : Fin p ↦ quaternionicContentCoordinates α β (.inl j)))).re :=
  minusculeSimpleWeight_nonnegative_of_antitone _
    (quaternionicContentCoordinates_antitone_left hα hβ)
    (fun j ↦ (quaternionicContentCoordinates_pos hα hβ (.inl j)).le) i

theorem quaternionicContent_right_simple_nonnegative
    (hα : Antitone α) (hβ : Antitone β) (i : Fin q) :
    0 ≤ (minusculeSimpleWeight i
      (symplecticDiagonalParameter
        (fun j : Fin q ↦ quaternionicContentCoordinates α β (.inr j)))).re :=
  minusculeSimpleWeight_nonnegative_of_antitone _
    (quaternionicContentCoordinates_antitone_right hα hβ)
    (fun j ↦ (quaternionicContentCoordinates_pos hα hβ (.inr j)).le) i

end ClassicalFPP.SectionFive
