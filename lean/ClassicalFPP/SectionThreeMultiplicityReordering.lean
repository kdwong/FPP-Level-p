import ClassicalFPP.SectionThreeFormUniqueness

noncomputable section

namespace ClassicalFPP.SectionThree

/-- A normalized sorting comparison on regular parameters, with fixed
lowest-type and compact-space embeddings. No invertibility of the generic
sorting map, or of an ambient map at a singular parameter, is assumed.
The adjoint and normalization identities determine the generic congruence. -/
structure NormalizedSortingComparison
    (A U V V' E E' T : Type*) [Ring A] [Algebra ℂ A]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup E] [Module ℂ E]
    [AddCommGroup E'] [Module ℂ E'] where
  regular : Set T
  action : T → A →ₐ[ℂ] Module.End ℂ V
  sourceAction : T → A →ₐ[ℂ] Module.End ℂ V'
  dagger : A → A
  lowest : U →ₗ[ℂ] V
  sourceLowest : U →ₗ[ℂ] V'
  projection : V →ₗ[ℂ] U
  sourceProjection : V' →ₗ[ℂ] U
  projection_lowest : ∀ u, projection (lowest u) = u
  sourceProjection_lowest : ∀ u, sourceProjection (sourceLowest u) = u
  reference : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ
  form : T → V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ
  sourceForm : T → V' →ₗ⋆[ℂ] V' →ₗ[ℂ] ℂ
  generated : ∀ t ∈ regular,
    Submodule.span ℂ (Set.range fun d : A × U ↦ sourceAction t d.1 (sourceLowest d.2)) = ⊤
  sorting : ∀ t, t ∈ regular → V' →ₗ[ℂ] V
  intertwines : ∀ t ht D x, sorting t ht (sourceAction t D x) = action t D (sorting t ht x)
  preserves_lowest : ∀ t ht u, sorting t ht (sourceLowest u) = lowest u
  preserves_projection : ∀ t ht x, projection (sorting t ht x) = sourceProjection x
  adjoint : ∀ t ∈ regular, ∀ D x y,
    form t (action t D x) y = form t x (action t (dagger D) y)
  sourceAdjoint : ∀ t ∈ regular, ∀ D x y,
    sourceForm t (sourceAction t D x) y = sourceForm t x (sourceAction t (dagger D) y)
  orthogonal : ∀ t ∈ regular, ∀ x y,
    form t (lowest (projection x)) y = form t x (lowest (projection y))
  sourceOrthogonal : ∀ t ∈ regular, ∀ x y,
    sourceForm t (sourceLowest (sourceProjection x)) y =
      sourceForm t x (sourceLowest (sourceProjection y))
  normalized : ∀ t ∈ regular, ∀ u v, form t (lowest u) (lowest v) = reference u v
  sourceNormalized : ∀ t ∈ regular, ∀ u v,
    sourceForm t (sourceLowest u) (sourceLowest v) = reference u v
  compactEmbedding : E →ₗ[ℂ] V
  sourceCompactEmbedding : E' →ₗ[ℂ] V'
  compactForm : T → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ
  sourceCompactForm : T → E' →ₗ⋆[ℂ] E' →ₗ[ℂ] ℂ
  restriction : ∀ t ∈ regular, ∀ x y,
    compactForm t x y = form t (compactEmbedding x) (compactEmbedding y)
  sourceRestriction : ∀ t ∈ regular, ∀ x y,
    sourceCompactForm t x y = sourceForm t (sourceCompactEmbedding x) (sourceCompactEmbedding y)
  compactSorting : T → E' →ₗ[ℂ] E
  preserves_compact : ∀ t ht x,
    sorting t ht (sourceCompactEmbedding x) = compactEmbedding (compactSorting t x)

namespace NormalizedSortingComparison

variable {A U V V' E E' T : Type*} [Ring A] [Algebra ℂ A]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup E'] [Module ℂ E']
  (D : NormalizedSortingComparison A U V V' E E' T)

/-- The generic compact congruence follows from normalized invariance
on the generated module. It is not a field of the comparison. -/
theorem regular_congruence (t : T) (ht : t ∈ D.regular) (x y : E') :
    D.sourceCompactForm t x y =
      D.compactForm t (D.compactSorting t x) (D.compactSorting t y) := by
  rw [D.sourceRestriction t ht, D.restriction t ht]
  have he := normalized_form_congruence_of_enveloping_generation
    (D.action t) (D.sourceAction t) D.dagger D.lowest D.sourceLowest (D.generated t ht)
    (D.sorting t ht) (D.intertwines t ht) (D.preserves_lowest t ht)
    D.projection D.sourceProjection D.projection_lowest D.sourceProjection_lowest
    (D.preserves_projection t ht) D.reference (D.form t) (D.sourceForm t)
    (D.adjoint t ht) (D.sourceAdjoint t ht) (D.orthogonal t ht) (D.sourceOrthogonal t ht)
    (D.normalized t ht) (D.sourceNormalized t ht)
    (D.sourceCompactEmbedding x) (D.sourceCompactEmbedding y)
  simpa only [D.preserves_compact] using he

/-- Lemma 3.11 after specialization on the specified compact space.
The ambient sorting maps are used only at regular parameters. At the
chosen parameter, invertibility is required only for the compact map.
The parameter space may have any dimension. -/
theorem selected_quotient_indices_at_equality [TopologicalSpace T]
    {J J' : Type*} [AddCommGroup J] [Module ℂ J]
    [AddCommGroup J'] [Module ℂ J']
    [Module ℝ J] [IsScalarTower ℝ ℂ J] [Module ℝ J'] [IsScalarTower ℝ ℂ J']
    (t₀ : T) (ht₀ : t₀ ∈ closure D.regular)
    (R₀ : E' ≃ₗ[ℂ] E) (hR₀ : D.compactSorting t₀ = R₀.toLinearMap)
    (hleft : ∀ x y, ContinuousAt (fun t ↦ D.sourceCompactForm t x y) t₀)
    (hright : ∀ x y, ContinuousAt
      (fun t ↦ D.compactForm t (D.compactSorting t x) (D.compactSorting t y)) t₀)
    (q : E →ₗ[ℂ] J) (q' : E' →ₗ[ℂ] J')
    (hq : Function.Surjective q) (hq' : Function.Surjective q')
    (H : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ) (H' : J' →ₗ⋆[ℂ] J' →ₗ[ℂ] ℂ)
    (hH : H.SeparatingLeft) (hH' : H'.SeparatingLeft)
    (hpull : ∀ x y, D.compactForm t₀ x y = H (q x) (q y))
    (hpull' : ∀ x y, D.sourceCompactForm t₀ x y = H' (q' x) (q' y)) :
    let Q := (hermitianRealPart H).toQuadraticMap
    let Q' := (hermitianRealPart H').toQuadraticMap
    ∃ e : J' ≃ₗ[ℂ] J, (∀ x, e (q' x) = q (R₀ x)) ∧
      (∀ x y, H' x y = H (e x) (e y)) ∧ Module.finrank ℂ J' = Module.finrank ℂ J ∧
      sigPos Q' = sigPos Q ∧ sigNeg Q' = sigNeg Q := by
  exact selected_quotient_indices_at_regular_limit D.regular t₀ ht₀
    D.compactForm D.sourceCompactForm D.compactSorting R₀ hR₀ hleft hright
    D.regular_congruence q q' hq hq' H H' hH hH' hpull hpull'

end NormalizedSortingComparison
end ClassicalFPP.SectionThree
