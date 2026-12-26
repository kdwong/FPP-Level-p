import ClassicalFPP.SectionThreeMultiplicityReordering
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Polynomial.Basic

noncomputable section

namespace ClassicalFPP.SectionThree

/-- Equality of the Gram coefficients of two spanning families induces
an isometry of the nondegenerate spaces, with the prescribed values on
the families. The families need not be linearly independent. -/
theorem selected_quotient_indices_of_equal_spanning_gram
    {I J J' : Type*} [AddCommGroup J] [Module ℂ J]
    [AddCommGroup J'] [Module ℂ J']
    [Module ℝ J] [IsScalarTower ℝ ℂ J] [Module ℝ J'] [IsScalarTower ℝ ℂ J']
    (f : I → J) (f' : I → J')
    (hf : Submodule.span ℂ (Set.range f) = ⊤)
    (hf' : Submodule.span ℂ (Set.range f') = ⊤)
    (H : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ) (H' : J' →ₗ⋆[ℂ] J' →ₗ[ℂ] ℂ)
    (hH : H.SeparatingLeft) (hH' : H'.SeparatingLeft)
    (hGram : ∀ i j, H' (f' i) (f' j) = H (f i) (f j)) :
    let Q := (hermitianRealPart H).toQuadraticMap
    let Q' := (hermitianRealPart H').toQuadraticMap
    ∃ e : J' ≃ₗ[ℂ] J, (∀ i, e (f' i) = f i) ∧
      (∀ x y, H' x y = H (e x) (e y)) ∧ Module.finrank ℂ J' = Module.finrank ℂ J ∧
      sigPos Q' = sigPos Q ∧ sigNeg Q' = sigNeg Q := by
  classical
  let q := Finsupp.linearCombination ℂ f
  let q' := Finsupp.linearCombination ℂ f'
  have hq : Function.Surjective q := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hf]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨Finsupp.single i 1, by simp [q]⟩
  have hq' : Function.Surjective q' := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hf']
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨Finsupp.single i 1, by simp [q']⟩
  have he (x y : I →₀ ℂ) : H' (q' x) (q' y) = H (q x) (q y) := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
    | single i c =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y z hy hz => simp only [map_add, hy, hz]
      | single j d =>
        simp only [q, q', Finsupp.linearCombination_single, map_smulₛₗ,
          LinearMap.smul_apply, hGram]
  obtain ⟨e, heq, hform, hdim, hpos, hneg⟩ := selected_quotient_indices_of_reordering
    (LinearEquiv.refl ℂ (I →₀ ℂ)) q q' hq hq' H H' hH hH' he
  refine ⟨e, ?_, hform, hdim, hpos, hneg⟩
  intro i
  simpa only [q, q', Finsupp.linearCombination_single, one_smul, LinearEquiv.refl_apply]
    using heq (Finsupp.single i 1)

/-- Specialization requires continuity only of Gram coefficients on
generating sections. It does not require a regular extension of the form
to the entire ambient compact isotypic space. -/
theorem selected_quotient_indices_of_spanning_gram_limit
    {T I J J' : Type*} [TopologicalSpace T]
    [AddCommGroup J] [Module ℂ J] [AddCommGroup J'] [Module ℂ J']
    [Module ℝ J] [IsScalarTower ℝ ℂ J] [Module ℝ J'] [IsScalarTower ℝ ℂ J']
    (S : Set T) (t₀ : T) (ht₀ : t₀ ∈ closure S)
    (G G' : T → I → I → ℂ)
    (hG : ∀ i j, ContinuousAt (fun t ↦ G t i j) t₀)
    (hG' : ∀ i j, ContinuousAt (fun t ↦ G' t i j) t₀)
    (hregular : ∀ t ∈ S, ∀ i j, G' t i j = G t i j)
    (f : I → J) (f' : I → J')
    (hf : Submodule.span ℂ (Set.range f) = ⊤)
    (hf' : Submodule.span ℂ (Set.range f') = ⊤)
    (H : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ) (H' : J' →ₗ⋆[ℂ] J' →ₗ[ℂ] ℂ)
    (hH : H.SeparatingLeft) (hH' : H'.SeparatingLeft)
    (hvalue : ∀ i j, G t₀ i j = H (f i) (f j))
    (hvalue' : ∀ i j, G' t₀ i j = H' (f' i) (f' j)) :
    let Q := (hermitianRealPart H).toQuadraticMap
    let Q' := (hermitianRealPart H').toQuadraticMap
    ∃ e : J' ≃ₗ[ℂ] J, (∀ i, e (f' i) = f i) ∧
      (∀ x y, H' x y = H (e x) (e y)) ∧ Module.finrank ℂ J' = Module.finrank ℂ J ∧
      sigPos Q' = sigPos Q ∧ sigNeg Q' = sigNeg Q := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp ht₀
  apply selected_quotient_indices_of_equal_spanning_gram f f' hf hf' H H' hH hH'
  intro i j
  rw [← hvalue', ← hvalue]
  have hl := (hG' i j).tendsto.mono_left (nhdsWithin_le_nhds (s := S))
  have hr := (hG i j).tendsto.mono_left (nhdsWithin_le_nhds (s := S))
  apply tendsto_nhds_unique_of_eventuallyEq hl hr
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hregular t ht i j

/-- The polynomial Gram identity gives the continuity required for
specialization, even when the spaces carrying the forms vary. -/
theorem gram_coefficients_continuous_of_polynomial
    {T I : Type*} [TopologicalSpace T] (r : T → ℝ) (t₀ : T)
    (hr : ContinuousAt r t₀) (G : T → I → I → ℂ)
    (hpoly : ∀ i j, ∃ p : Polynomial ℂ, ∀ t, G t i j = p.eval (r t : ℂ)) :
    ∀ i j, ContinuousAt (fun t ↦ G t i j) t₀ := by
  intro i j
  obtain ⟨p, hp⟩ := hpoly i j
  have he : (fun t ↦ G t i j) = fun t ↦ p.eval (r t : ℂ) := funext hp
  rw [he]
  exact p.continuous.continuousAt.comp (Complex.continuous_ofReal.continuousAt.comp hr)

namespace NormalizedSortingComparison

variable {A U V V' E E' T : Type*} [Ring A] [Algebra ℂ A]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup E'] [Module ℂ E']
  (D : NormalizedSortingComparison A U V V' E E' T)

/-- The generic normalized sorting congruence specializes on enveloping
generating sections. Only their Gram coefficients must be continuous.
No ambient sorting equivalence or ambient form at the limiting parameter
is required. -/
theorem selected_quotient_indices_of_generating_sections [TopologicalSpace T]
    {I J J' : Type*} [AddCommGroup J] [Module ℂ J]
    [AddCommGroup J'] [Module ℂ J']
    [Module ℝ J] [IsScalarTower ℝ ℂ J] [Module ℝ J'] [IsScalarTower ℝ ℂ J']
    (t₀ : T) (ht₀ : t₀ ∈ closure D.regular)
    (w : T → I → E) (w' : T → I → E')
    (hw : ∀ t ∈ D.regular, ∀ i, D.compactSorting t (w' t i) = w t i)
    (G G' : T → I → I → ℂ)
    (hG : ∀ i j, ContinuousAt (fun t ↦ G t i j) t₀)
    (hG' : ∀ i j, ContinuousAt (fun t ↦ G' t i j) t₀)
    (hregular : ∀ t ∈ D.regular, ∀ i j,
      G t i j = D.compactForm t (w t i) (w t j))
    (hregular' : ∀ t ∈ D.regular, ∀ i j,
      G' t i j = D.sourceCompactForm t (w' t i) (w' t j))
    (f : I → J) (f' : I → J')
    (hf : Submodule.span ℂ (Set.range f) = ⊤)
    (hf' : Submodule.span ℂ (Set.range f') = ⊤)
    (H : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ) (H' : J' →ₗ⋆[ℂ] J' →ₗ[ℂ] ℂ)
    (hH : H.SeparatingLeft) (hH' : H'.SeparatingLeft)
    (hvalue : ∀ i j, G t₀ i j = H (f i) (f j))
    (hvalue' : ∀ i j, G' t₀ i j = H' (f' i) (f' j)) :
    let Q := (hermitianRealPart H).toQuadraticMap
    let Q' := (hermitianRealPart H').toQuadraticMap
    ∃ e : J' ≃ₗ[ℂ] J, (∀ i, e (f' i) = f i) ∧
      (∀ x y, H' x y = H (e x) (e y)) ∧ Module.finrank ℂ J' = Module.finrank ℂ J ∧
      sigPos Q' = sigPos Q ∧ sigNeg Q' = sigNeg Q := by
  apply selected_quotient_indices_of_spanning_gram_limit D.regular t₀ ht₀ G G' hG hG'
    (fun t ht i j ↦ ?_) f f' hf hf' H H' hH hH' hvalue hvalue'
  rw [hregular' t ht, D.regular_congruence t ht, hw t ht, hw t ht, hregular t ht]

end NormalizedSortingComparison
end ClassicalFPP.SectionThree
