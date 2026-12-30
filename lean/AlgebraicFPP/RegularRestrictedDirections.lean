import SharedGK.Modules.Basic
import ClassicalFPP.AdaptedPositiveCartan

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP

/-- A finite collection of nonzero complex linear forms admits a simultaneous
regular direction preserving every strict sign at the prescribed element. -/
theorem regular_preserving_signs {ι E : Type*} [Finite ι] [AddCommGroup E] [Module ℂ E]
    (L : ι → Module.Dual ℂ E) (hn : ∀ i, L i ≠ 0) (H : E) :
    ∃ V : E, (∀ i, (L i V).re ≠ 0) ∧
      ∀ i, (L i H).re ≠ 0 → (0 < (L i V).re ↔ 0 < (L i H).re) := by
  classical
  let f (i : ι) := Complex.reLm.comp ((L i).restrictScalars ℝ)
  have h (i : ι) : ∃ Y, f i Y ≠ 0 := by
    obtain ⟨X,hX⟩ := DFunLike.ne_iff.mp (hn i)
    change L i X ≠ 0 at hX
    by_cases hr : (L i X).re ≠ 0
    · exact ⟨X,hr⟩
    have hi : (L i X).im ≠ 0 := fun hz ↦ hX (Complex.ext (not_not.mp hr) hz)
    refine ⟨Complex.I • X,?_⟩
    change (L i (Complex.I • X)).re ≠ 0
    simpa [Complex.mul_re] using neg_ne_zero.mpr hi
  obtain ⟨W, hW⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f h
  letI := Fintype.ofFinite ι
  let a (α : ι) : ℝ := (L α H).re
  let b (α : ι) : ℝ := (L α W).re
  let S : Set ℝ := Set.range fun α : ι ↦ -(a α) / b α
  let U : Set ℝ := {t | ∀ α : ι, a α ≠ 0 → 0 < a α * (a α + t * b α)}
  have hU : IsOpen U := by
    let F : Finset ι := Finset.univ.filter (fun α ↦ a α ≠ 0)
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
      (Set.finite_range fun α : ι ↦ -(a α) / b α)
  obtain ⟨t, htS, htU⟩ := hd.exists_mem_open hU ⟨0, hU0⟩
  let V : E := H + (t : ℂ) • W
  have hvalue (α : ι) : (L α V).re = a α + t * b α := by
    simp only [V, map_add, Complex.add_re]
    simp [a, b, smul_eq_mul, Complex.mul_re]
  refine ⟨V, ?_, ?_⟩
  · intro α
    rw [hvalue]
    intro he
    have ht : t = -(a α) / b α :=
      (eq_div_iff (show b α ≠ 0 from hW α)).mpr (by linarith only [he])
    exact htS ⟨α, ht.symm⟩
  · intro α ha
    have hp : 0 < a α * (a α + t * b α) := htU α ha
    rw [hvalue]
    rcases (mul_pos_iff.mp hp) with h | h
    · exact iff_of_true h.2 h.1
    · exact iff_of_false (not_lt_of_ge h.2.le) (not_lt_of_ge h.1.le)

end ClassicalFPP
