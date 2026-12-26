import ClassicalFPP.InfinitesimalCharacter
import Mathlib.Algebra.Module.Submodule.Union

/-! Regular positive Cartans adapted to a prescribed grading element. -/

noncomputable section

open LieAlgebra

namespace ClassicalFPP

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [IsKilling ℂ g]

private def rootRealEvaluation (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (α : h.root) :
    Module.Dual ℝ h :=
  Complex.reLm.comp (α.1.toLinear.restrictScalars ℝ)

private theorem rootRealEvaluation_exists_ne_zero (h : LieSubalgebra ℂ g)
    [h.IsCartanSubalgebra] (α : h.root) :
    ∃ X : h, rootRealEvaluation h α X ≠ 0 := by
  obtain ⟨X, hX⟩ : ∃ X : h, α.1 X ≠ 0 :=
    Function.ne_iff.mp (h.isNonZero_coe_root α)
  by_cases hr : (α.1 X).re ≠ 0
  · exact ⟨X, by simpa [rootRealEvaluation] using hr⟩
  · refine ⟨Complex.I • X, ?_⟩
    have hi : (α.1 X).im ≠ 0 := by
      intro hz
      exact hX (Complex.ext (not_not.mp hr) hz)
    change (α.1 (Complex.I • X)).re ≠ 0
    rw [map_smul]
    simpa [rootRealEvaluation, Complex.mul_re] using neg_ne_zero.mpr hi

theorem exists_regular_real_evaluation (h : LieSubalgebra ℂ g)
    [h.IsCartanSubalgebra] :
    ∃ V : h, ∀ α : h.root, (α.1 V).re ≠ 0 := by
  obtain ⟨V, hV⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (rootRealEvaluation h) (rootRealEvaluation_exists_ne_zero h)
  exact ⟨V, by simpa [rootRealEvaluation] using hV⟩

/-- Every grading in a complex Cartan admits a regular positive element
whose positive roots have nonnegative grading. -/
theorem exists_regular_adapted_element (h : LieSubalgebra ℂ g)
    [h.IsCartanSubalgebra] (H : h) :
    ∃ V : h, (∀ α : h.root, (α.1 V).re ≠ 0) ∧
      ∀ α : h.root, 0 < (α.1 V).re → 0 ≤ (α.1 H).re := by
  classical
  obtain ⟨W, hW⟩ := exists_regular_real_evaluation h
  let a (α : h.root) : ℝ := (α.1 H).re
  let b (α : h.root) : ℝ := (α.1 W).re
  let S : Set ℝ := Set.range fun α : h.root ↦ -(a α) / b α
  let U : Set ℝ := {t | ∀ α : h.root, a α ≠ 0 → 0 < a α * (a α + t * b α)}
  have hU : IsOpen U := by
    let F : Finset h.root := Finset.univ.filter (fun α ↦ a α ≠ 0)
    have ho := isOpen_biInter_finset (s := F)
      (f := fun α ↦ {t : ℝ | 0 < a α * (a α + t * b α)})
      (fun α _ ↦ isOpen_lt continuous_const
        (continuous_const.mul (continuous_const.add
          (continuous_id.mul continuous_const))))
    simpa only [U, F, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.ofPred_forall, Finset.coe_filter, Finset.coe_univ,
      Set.mem_setOf_eq] using ho
  have hU0 : (0 : ℝ) ∈ U := by
    intro α ha
    simpa only [zero_mul, add_zero, pow_two] using sq_pos_of_ne_zero ha
  have hd : Dense Sᶜ := by
    rw [Set.compl_eq_univ_sdiff]
    exact dense_univ.sdiff_finite
      (Set.finite_range fun α : h.root ↦ -(a α) / b α)
  obtain ⟨t, htS, htU⟩ := hd.exists_mem_open hU ⟨0, hU0⟩
  let V : h := H + (t : ℂ) • W
  have hvalue (α : h.root) : (α.1 V).re = a α + t * b α := by
    have hs := (α.1.toLinear).map_smul (t : ℂ) W
    simp only [V, map_add, Complex.add_re]
    rw [show α.1 ((t : ℂ) • W) = (t : ℂ) • α.1 W from hs]
    simp [a, b, smul_eq_mul, Complex.mul_re]
  refine ⟨V, ?_, ?_⟩
  · intro α
    rw [hvalue]
    intro he
    have ht : t = -(a α) / b α :=
      (eq_div_iff (hW α)).mpr (by linarith only [he])
    exact htS ⟨α, ht.symm⟩
  · intro α hv
    by_contra hn
    have ha : a α < 0 := lt_of_not_ge hn
    have hp : 0 < a α * (a α + t * b α) := htU α (ne_of_lt ha)
    have hv' : 0 < a α + t * b α := (hvalue α) ▸ hv
    exact (not_lt_of_ge hp.le) (mul_neg_of_neg_of_pos ha hv')

/-- A regular positive Cartan adapted to the given grading element. -/
def positiveCartanAdaptedTo (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (H : h) : PositiveCartan g where
  h := h
  positiveElement := (exists_regular_adapted_element h H).choose
  regular := (exists_regular_adapted_element h H).choose_spec.1

theorem positiveCartanAdaptedTo_adapted (h : LieSubalgebra ℂ g)
    [h.IsCartanSubalgebra] (H : h)
    (α : (positiveCartanAdaptedTo h H).h.root)
    (hα : (positiveCartanAdaptedTo h H).rootBase.IsPos α) :
    0 ≤ (α.1 H).re := by
  have hp := ((positiveCartanAdaptedTo h H).rootBase_isPos_iff α).mp hα
  exact (exists_regular_adapted_element h H).choose_spec.2 α hp

end ClassicalFPP
