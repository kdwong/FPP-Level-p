import ClassicalFPP.AdaptedPositiveCartan
import Mathlib.Topology.Order.DenselyOrdered

/-! Regular adapted Cartans with prescribed strict positive functionals. -/

noncomputable section

open LieAlgebra

namespace ClassicalFPP

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [IsKilling ℂ g]

private theorem realEvaluation_add_smul (h : LieSubalgebra ℂ g)
    (f : Module.Dual ℂ h) (X Y : h) (t : ℝ) :
    (f (X + (t : ℂ) • Y)).re = (f X).re + t * (f Y).re := by
  have hs := f.map_smul (t : ℂ) Y
  rw [map_add, hs, Complex.add_re]
  simp [smul_eq_mul, Complex.mul_re]

/-- Suppose the grading is nonnegative on finitely many functionals and a
second Cartan element is strictly positive on them. One may choose an
adapted regular element which is strictly positive on the same functionals. -/
theorem exists_regular_adapted_element_prescribed
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (H V₀ : h) {ι : Type*} [Fintype ι]
    (f : ι → Module.Dual ℂ h)
    (hH : ∀ i, 0 ≤ (f i H).re)
    (hV₀ : ∀ i, 0 < (f i V₀).re) :
    ∃ V : h, (∀ α : h.root, (α.1 V).re ≠ 0) ∧
      (∀ α : h.root, 0 < (α.1 V).re → 0 ≤ (α.1 H).re) ∧
      ∀ i, 0 < (f i V).re := by
  classical
  obtain ⟨W, hW⟩ := exists_regular_real_evaluation h
  let c (i : ι) : ℝ := (f i V₀).re
  let d (i : ι) : ℝ := (f i W).re
  let U₁ : Set ℝ := {s | ∀ i : ι, 0 < c i + s * d i}
  have hU₁ : IsOpen U₁ := by
    let F : Finset ι := Finset.univ
    have ho := isOpen_biInter_finset (s := F)
      (f := fun i ↦ {s : ℝ | 0 < c i + s * d i})
      (fun i _ ↦ isOpen_lt continuous_const
        (continuous_const.add (continuous_id.mul continuous_const)))
    simpa [U₁, F, Set.ofPred_forall] using ho
  have hU₁0 : (0 : ℝ) ∈ U₁ := by
    intro i
    simpa only [zero_mul, add_zero] using hV₀ i
  let S : Set ℝ := Set.range fun α : h.root ↦
    -((α.1 V₀).re) / (α.1 W).re
  have hd : Dense Sᶜ := by
    rw [Set.compl_eq_univ_sdiff]
    exact dense_univ.sdiff_finite (Set.finite_range fun α : h.root ↦
      -((α.1 V₀).re) / (α.1 W).re)
  obtain ⟨s, hsS, hsU₁⟩ := hd.exists_mem_open hU₁ ⟨0, hU₁0⟩
  let W₁ : h := V₀ + (s : ℂ) • W
  have hW₁ (α : h.root) : (α.1 W₁).re ≠ 0 := by
    change ((α.1.toLinear) (V₀ + (s : ℂ) • W)).re ≠ 0
    rw [realEvaluation_add_smul]
    intro hz
    change (α.1 V₀).re + s * (α.1 W).re = 0 at hz
    have hs : s = -((α.1 V₀).re) / (α.1 W).re :=
      (eq_div_iff (hW α)).mpr (by linarith only [hz])
    exact hsS ⟨α, hs.symm⟩
  have hfW₁ (i : ι) : 0 < (f i W₁).re := by
    change 0 < (f i (V₀ + (s : ℂ) • W)).re
    rw [realEvaluation_add_smul]
    exact hsU₁ i
  let a (α : h.root) : ℝ := (α.1 H).re
  let b (α : h.root) : ℝ := (α.1 W₁).re
  let U₂ : Set ℝ := {t | ∀ α : h.root,
    a α ≠ 0 → 0 < a α * (a α + t * b α)}
  have hU₂ : IsOpen U₂ := by
    let F : Finset h.root := Finset.univ.filter (fun α ↦ a α ≠ 0)
    have ho := isOpen_biInter_finset (s := F)
      (f := fun α ↦ {t : ℝ | 0 < a α * (a α + t * b α)})
      (fun α _ ↦ isOpen_lt continuous_const
        (continuous_const.mul (continuous_const.add
          (continuous_id.mul continuous_const))))
    simpa only [U₂, F, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.ofPred_forall, Finset.coe_filter, Finset.coe_univ,
      Set.mem_ofPred_eq] using ho
  have hU₂0 : (0 : ℝ) ∈ U₂ := by
    intro α ha
    simpa only [zero_mul, add_zero, pow_two] using sq_pos_of_ne_zero ha
  obtain ⟨t, htU₂, htpos⟩ :=
    nonempty_nhds_inter_Ioi (hU₂.mem_nhds hU₂0)
      (not_isMax_iff.mpr ⟨(1 : ℝ), by norm_num⟩)
  let V : h := H + (t : ℂ) • W₁
  have hvalue (α : h.root) : (α.1 V).re = a α + t * b α :=
    realEvaluation_add_smul h α.1 H W₁ t
  refine ⟨V, ?_, ?_, ?_⟩
  · intro α
    rw [hvalue]
    intro hz
    by_cases ha : a α = 0
    · have hb : b α ≠ 0 := hW₁ α
      have hmul : t * b α ≠ 0 := mul_ne_zero (ne_of_gt htpos) hb
      exact hmul (by simpa only [ha, zero_add] using hz)
    · have hprod := htU₂ α ha
      exact (ne_of_gt hprod) (by rw [hz, mul_zero])
  · intro α hv
    by_contra hn
    have ha : a α < 0 := lt_of_not_ge hn
    have hprod := htU₂ α (ne_of_lt ha)
    have hv' : 0 < a α + t * b α := (hvalue α) ▸ hv
    exact (not_lt_of_ge hprod.le) (mul_neg_of_neg_of_pos ha hv')
  · intro i
    change 0 < (f i (H + (t : ℂ) • W₁)).re
    rw [realEvaluation_add_smul]
    exact lt_of_le_of_lt (hH i) (by
      have hmul := mul_pos htpos (hfW₁ i)
      linarith)

end ClassicalFPP
