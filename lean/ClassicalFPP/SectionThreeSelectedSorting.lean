import ClassicalFPP.SectionThreeCompactSorting
import ClassicalFPP.SectionThreeGramSpecialization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance selectedSortingReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance selectedSortingTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

/-- Two selected irreducible quotients of a common compact and enveloping
source have isometric detecting spaces when their forms have the same
lowest-type normalization. This applies to a sorting operator by composing
the target quotient map with that operator. No descent of the sorting
operator to the selected quotients is assumed. -/
theorem selected_isotypic_isometry_of_compact_normalization
    {K g U F V J₁ J₂ : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup J₁] [Module ℂ J₁] [AddCommGroup J₂] [Module ℂ J₂]
    (μ : Representation ℂ K U) (τ : Representation ℂ K F)
    [IsIrreducible μ] [IsIrreducible τ]
    (ρ : Representation ℂ K V) [IsSemisimpleRepresentation ρ]
    (π : UniversalEnvelopingAlgebra ℂ g →ₐ[ℂ] Module.End ℂ V)
    (dagger : UniversalEnvelopingAlgebra ℂ g → UniversalEnvelopingAlgebra ℂ g)
    (κ₁ : Representation ℂ K J₁) (κ₂ : Representation ℂ K J₂)
    [IsSemisimpleRepresentation κ₁] [IsSemisimpleRepresentation κ₂]
    (σ₁ : g →ₗ⁅ℂ⁆ Module.End ℂ J₁) (σ₂ : g →ₗ⁅ℂ⁆ Module.End ℂ J₂)
    [IsSimpleModule (jointActionAlgebra κ₁ σ₁) J₁]
    [IsSimpleModule (jointActionAlgebra κ₂ σ₂) J₂]
    (a : K → g → g)
    (hc₁ : ∀ k X v, κ₁ k (σ₁ X v) = σ₁ (a k X) (κ₁ k v))
    (hc₂ : ∀ k X v, κ₂ k (σ₂ X v) = σ₂ (a k X) (κ₂ k v))
    (q₁ : ρ.IntertwiningMap κ₁) (q₂ : ρ.IntertwiningMap κ₂)
    (hq₁ : ∀ D x, q₁ (π D x) = lift ℂ σ₁ D (q₁ x))
    (hq₂ : ∀ D x, q₂ (π D x) = lift ℂ σ₂ D (q₂ x))
    (j : μ.IntertwiningMap ρ) (hj₁ : q₁.comp j ≠ 0) (hj₂ : q₂.comp j ≠ 0)
    (bμ : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hsμ : bμ.IsSymm)
    (hpμ : ∀ u, u ≠ 0 → 0 < (bμ u u).re)
    (hiμ : ∀ k u v, bμ (μ k u) (μ k v) = bμ u v)
    (bτ : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) (hsτ : bτ.IsSymm)
    (hpτ : ∀ u, u ≠ 0 → 0 < (bτ u u).re)
    (hiτ : ∀ k u v, bτ (τ k u) (τ k v) = bτ u v)
    (H₁ : J₁ →ₗ⋆[ℂ] J₁ →ₗ[ℂ] ℂ) (H₂ : J₂ →ₗ⋆[ℂ] J₂ →ₗ[ℂ] ℂ)
    (hs₁ : H₁.IsSymm) (hs₂ : H₂.IsSymm)
    (hn₁ : H₁.Nondegenerate) (hn₂ : H₂.Nondegenerate)
    (hi₁ : ∀ k x y, H₁ (κ₁ k x) (κ₁ k y) = H₁ x y)
    (hi₂ : ∀ k x y, H₂ (κ₂ k x) (κ₂ k y) = H₂ x y)
    (ha₁ : ∀ D x y, H₁ (lift ℂ σ₁ D x) y = H₁ x (lift ℂ σ₁ (dagger D) y))
    (ha₂ : ∀ D x y, H₂ (lift ℂ σ₂ D x) y = H₂ x (lift ℂ σ₂ (dagger D) y))
    (hnorm : ∀ x y : isotypic μ ρ, H₂ (q₂ x) (q₂ y) = H₁ (q₁ x) (q₁ y))
    (p₁ : J₁ →ₗ[ℂ] isotypic τ κ₁) (p₂ : J₂ →ₗ[ℂ] isotypic τ κ₂)
    (hp₁ : ∀ x : isotypic τ κ₁, p₁ x = x) (hp₂ : ∀ x : isotypic τ κ₂, p₂ x = x)
    (ho₁ : ∀ x y, H₁ (p₁ x) y = H₁ x (p₁ y))
    (ho₂ : ∀ x y, H₂ (p₂ x) y = H₂ x (p₂ y)) :
    let B₁ := H₁.domRestrict₁₂ (isotypic τ κ₁) (isotypic τ κ₁)
    let B₂ := H₂.domRestrict₁₂ (isotypic τ κ₂) (isotypic τ κ₂)
    ∃ e : isotypic τ κ₂ ≃ₗ[ℂ] isotypic τ κ₁,
      (∀ D u, e (p₂ (lift ℂ σ₂ D (q₂ (j u)))) = p₁ (lift ℂ σ₁ D (q₁ (j u)))) ∧
      (∀ x y, B₂ x y = B₁ (e x) (e y)) ∧
      Module.finrank ℂ (isotypic τ κ₂) = Module.finrank ℂ (isotypic τ κ₁) ∧
      sigPos (hermitianRealPart B₂).toQuadraticMap = sigPos (hermitianRealPart B₁).toQuadraticMap ∧
      sigNeg (hermitianRealPart B₂).toQuadraticMap = sigNeg (hermitianRealPart B₁).toQuadraticMap := by
  intro B₁ B₂
  let C₁ := (H₁.comp q₁.toLinearMap).compl₂ q₁.toLinearMap
  let C₂ := (H₂.comp q₂.toLinearMap).compl₂ q₂.toLinearMap
  have hCs₁ : C₁.IsSymm := ⟨fun x y ↦ hs₁.eq (q₁ x) (q₁ y)⟩
  have hCs₂ : C₂.IsSymm := ⟨fun x y ↦ hs₂.eq (q₂ x) (q₂ y)⟩
  have hCi₁ (k : K) (x y : V) : C₁ (ρ k x) (ρ k y) = C₁ x y := by
    change H₁ (q₁ (ρ k x)) (q₁ (ρ k y)) = H₁ (q₁ x) (q₁ y)
    rw [q₁.isIntertwining, q₁.isIntertwining, hi₁]
  have hCi₂ (k : K) (x y : V) : C₂ (ρ k x) (ρ k y) = C₂ x y := by
    change H₂ (q₂ (ρ k x)) (q₂ (ρ k y)) = H₂ (q₂ x) (q₂ y)
    rw [q₂.isIntertwining, q₂.isIntertwining, hi₂]
  have hCa₁ (D) (x y : V) : C₁ (π D x) y = C₁ x (π (dagger D) y) := by
    change H₁ (q₁ (π D x)) (q₁ y) = H₁ (q₁ x) (q₁ (π (dagger D) y))
    rw [hq₁, hq₁, ha₁]
  have hCa₂ (D) (x y : V) : C₂ (π D x) y = C₂ x (π (dagger D) y) := by
    change H₂ (q₂ (π D x)) (q₂ y) = H₂ (q₂ x) (q₂ (π (dagger D) y))
    rw [hq₂, hq₂, ha₂]
  obtain ⟨P, hP, hGram⟩ := exists_compact_sorting_gram_projection μ τ ρ ρ
    bμ hsμ hpμ hiμ bτ hsτ hpτ hiτ (Set.univ : Set Unit)
    (fun _ ↦ π) (fun _ ↦ π) dagger (fun _ ↦ IntertwiningMap.id ρ)
    (fun _ _ _ _ ↦ rfl) (fun _ ↦ C₁) (fun _ ↦ C₂)
    (fun _ _ ↦ hCs₁) (fun _ _ ↦ hCs₂) (fun _ _ ↦ hCi₁) (fun _ _ ↦ hCi₂)
    (fun _ _ ↦ hCa₁) (fun _ _ ↦ hCa₂) (fun _ _ ↦ hnorm)
  have hnP₁ (x : V) : (p₁ (q₁ x) : J₁) = q₁ (P x) :=
    hermitian_isotypic_projection_natural τ ρ κ₁ bτ hsτ hpτ hiτ P hP q₁ p₁ hp₁
      H₁ hn₁.1 hi₁ ho₁ x
  have hnP₂ (x : V) : (p₂ (q₂ x) : J₂) = q₂ (P x) :=
    hermitian_isotypic_projection_natural τ ρ κ₂ bτ hsτ hpτ hiτ P hP q₂ p₂ hp₂
      H₂ hn₂.1 hi₂ ho₂ x
  let j₁ := q₁.comp j
  let j₂ := q₂.comp j
  let f₁ (d : UniversalEnvelopingAlgebra ℂ g × U) := p₁ (lift ℂ σ₁ d.1 (j₁ d.2))
  let f₂ (d : UniversalEnvelopingAlgebra ℂ g × U) := p₂ (lift ℂ σ₂ d.1 (j₂ d.2))
  have hjn₁ : ∃ u, j₁ u ≠ 0 := by
    by_contra h
    apply hj₁
    ext u
    exact not_ne_iff.mp (not_exists.mp h u)
  have hjn₂ : ∃ u, j₂ u ≠ 0 := by
    by_contra h
    apply hj₂
    ext u
    exact not_ne_iff.mp (not_exists.mp h u)
  have hg₁ := enveloping_seed_span_eq_top κ₁ σ₁ a hc₁ j₁.toLinearMap hjn₁
    (fun k u ↦ ⟨μ k u, j₁.isIntertwining _ _ k u⟩)
  have hg₂ := enveloping_seed_span_eq_top κ₂ σ₂ a hc₂ j₂.toLinearMap hjn₂
    (fun k u ↦ ⟨μ k u, j₂.isIntertwining _ _ k u⟩)
  have hf₁ : Submodule.span ℂ (Set.range f₁) = ⊤ := by
    change Submodule.span ℂ (Set.range (p₁ ∘
      fun d : UniversalEnvelopingAlgebra ℂ g × U ↦ lift ℂ σ₁ d.1 (j₁.toLinearMap d.2))) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, hg₁, Submodule.map_top,
      LinearMap.range_eq_top.mpr (fun x ↦ ⟨x.val, hp₁ x⟩)]
  have hf₂ : Submodule.span ℂ (Set.range f₂) = ⊤ := by
    change Submodule.span ℂ (Set.range (p₂ ∘
      fun d : UniversalEnvelopingAlgebra ℂ g × U ↦ lift ℂ σ₂ d.1 (j₂.toLinearMap d.2))) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, hg₂, Submodule.map_top,
      LinearMap.range_eq_top.mpr (fun x ↦ ⟨x.val, hp₂ x⟩)]
  have he₁ (D) (u : U) : (p₁ (lift ℂ σ₁ D (j₁ u)) : J₁) = q₁ (P (π D (j u))) := by
    change (p₁ (lift ℂ σ₁ D (q₁ (j u))) : J₁) = _
    rw [← hq₁]
    exact hnP₁ _
  have he₂ (D) (u : U) : (p₂ (lift ℂ σ₂ D (j₂ u)) : J₂) = q₂ (P (π D (j u))) := by
    change (p₂ (lift ℂ σ₂ D (q₂ (j u))) : J₂) = _
    rw [← hq₂]
    exact hnP₂ _
  have hg (d e : UniversalEnvelopingAlgebra ℂ g × U) : B₂ (f₂ d) (f₂ e) = B₁ (f₁ d) (f₁ e) := by
    change H₂ (p₂ (lift ℂ σ₂ d.1 (j₂ d.2))) (p₂ (lift ℂ σ₂ e.1 (j₂ e.2))) =
      H₁ (p₁ (lift ℂ σ₁ d.1 (j₁ d.2))) (p₁ (lift ℂ σ₁ e.1 (j₁ e.2)))
    rw [he₁, he₁, he₂, he₂]
    exact hGram () (Set.mem_univ ()) d.1 e.1 ⟨j d.2, ⟨j ⊗ₜ[ℂ] d.2, rfl⟩⟩
      ⟨j e.2, ⟨j ⊗ₜ[ℂ] e.2, rfl⟩⟩
  have hnB₁ : B₁.SeparatingLeft :=
    (isotypic_nondegenerate_of_positive_reference τ κ₁ bτ hsτ hpτ hiτ H₁ hn₁ hs₁ hi₁).1
  have hnB₂ : B₂.SeparatingLeft :=
    (isotypic_nondegenerate_of_positive_reference τ κ₂ bτ hsτ hpτ hiτ H₂ hn₂ hs₂ hi₂).1
  obtain ⟨e, he, hform, hdim, hpos, hneg⟩ := selected_quotient_indices_of_equal_spanning_gram
    f₁ f₂ hf₁ hf₂ B₁ B₂ hnB₁ hnB₂ hg
  exact ⟨e, fun D u ↦ he (D, u), hform, hdim, hpos, hneg⟩

/-- The regular-parameter assertion of Lemma 3.11 for an actual compact
and enveloping sorting intertwiner. The induced map on the detecting
spaces is constructed from the independently selected quotients. -/
theorem selected_sorting_isotypic_isometry
    {K g U F V W J₁ J₂ : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup J₁] [Module ℂ J₁] [AddCommGroup J₂] [Module ℂ J₂]
    (μ : Representation ℂ K U) (τ : Representation ℂ K F)
    [IsIrreducible μ] [IsIrreducible τ]
    (ρ : Representation ℂ K V) (η : Representation ℂ K W)
    [IsSemisimpleRepresentation ρ]
    (π : UniversalEnvelopingAlgebra ℂ g →ₐ[ℂ] Module.End ℂ V)
    (ψ : UniversalEnvelopingAlgebra ℂ g →ₐ[ℂ] Module.End ℂ W)
    (dagger : UniversalEnvelopingAlgebra ℂ g → UniversalEnvelopingAlgebra ℂ g)
    (R : ρ.IntertwiningMap η) (hR : ∀ D x, R (π D x) = ψ D (R x))
    (κ₁ : Representation ℂ K J₁) (κ₂ : Representation ℂ K J₂)
    [IsSemisimpleRepresentation κ₁] [IsSemisimpleRepresentation κ₂]
    (σ₁ : g →ₗ⁅ℂ⁆ Module.End ℂ J₁) (σ₂ : g →ₗ⁅ℂ⁆ Module.End ℂ J₂)
    [IsSimpleModule (jointActionAlgebra κ₁ σ₁) J₁]
    [IsSimpleModule (jointActionAlgebra κ₂ σ₂) J₂]
    (a : K → g → g)
    (hc₁ : ∀ k X v, κ₁ k (σ₁ X v) = σ₁ (a k X) (κ₁ k v))
    (hc₂ : ∀ k X v, κ₂ k (σ₂ X v) = σ₂ (a k X) (κ₂ k v))
    (q₁ : ρ.IntertwiningMap κ₁) (q₂ : η.IntertwiningMap κ₂)
    (hq₁ : ∀ D x, q₁ (π D x) = lift ℂ σ₁ D (q₁ x))
    (hq₂ : ∀ D x, q₂ (ψ D x) = lift ℂ σ₂ D (q₂ x))
    (j : μ.IntertwiningMap ρ) (hj₁ : q₁.comp j ≠ 0)
    (hj₂ : (q₂.comp R).comp j ≠ 0)
    (bμ : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hsμ : bμ.IsSymm)
    (hpμ : ∀ u, u ≠ 0 → 0 < (bμ u u).re)
    (hiμ : ∀ k u v, bμ (μ k u) (μ k v) = bμ u v)
    (bτ : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) (hsτ : bτ.IsSymm)
    (hpτ : ∀ u, u ≠ 0 → 0 < (bτ u u).re)
    (hiτ : ∀ k u v, bτ (τ k u) (τ k v) = bτ u v)
    (H₁ : J₁ →ₗ⋆[ℂ] J₁ →ₗ[ℂ] ℂ) (H₂ : J₂ →ₗ⋆[ℂ] J₂ →ₗ[ℂ] ℂ)
    (hs₁ : H₁.IsSymm) (hs₂ : H₂.IsSymm)
    (hn₁ : H₁.Nondegenerate) (hn₂ : H₂.Nondegenerate)
    (hi₁ : ∀ k x y, H₁ (κ₁ k x) (κ₁ k y) = H₁ x y)
    (hi₂ : ∀ k x y, H₂ (κ₂ k x) (κ₂ k y) = H₂ x y)
    (ha₁ : ∀ D x y, H₁ (lift ℂ σ₁ D x) y = H₁ x (lift ℂ σ₁ (dagger D) y))
    (ha₂ : ∀ D x y, H₂ (lift ℂ σ₂ D x) y = H₂ x (lift ℂ σ₂ (dagger D) y))
    (hnorm : ∀ x y : isotypic μ ρ,
      H₂ (q₂ (R x)) (q₂ (R y)) = H₁ (q₁ x) (q₁ y))
    (p₁ : J₁ →ₗ[ℂ] isotypic τ κ₁) (p₂ : J₂ →ₗ[ℂ] isotypic τ κ₂)
    (hp₁ : ∀ x : isotypic τ κ₁, p₁ x = x) (hp₂ : ∀ x : isotypic τ κ₂, p₂ x = x)
    (ho₁ : ∀ x y, H₁ (p₁ x) y = H₁ x (p₁ y))
    (ho₂ : ∀ x y, H₂ (p₂ x) y = H₂ x (p₂ y)) :
    let B₁ := H₁.domRestrict₁₂ (isotypic τ κ₁) (isotypic τ κ₁)
    let B₂ := H₂.domRestrict₁₂ (isotypic τ κ₂) (isotypic τ κ₂)
    ∃ e : isotypic τ κ₂ ≃ₗ[ℂ] isotypic τ κ₁,
      (∀ D u, e (p₂ (lift ℂ σ₂ D (q₂ (R (j u))))) = p₁ (lift ℂ σ₁ D (q₁ (j u)))) ∧
      (∀ x y, B₂ x y = B₁ (e x) (e y)) ∧
      Module.finrank ℂ (isotypic τ κ₂) = Module.finrank ℂ (isotypic τ κ₁) ∧
      sigPos (hermitianRealPart B₂).toQuadraticMap = sigPos (hermitianRealPart B₁).toQuadraticMap ∧
      sigNeg (hermitianRealPart B₂).toQuadraticMap = sigNeg (hermitianRealPart B₁).toQuadraticMap := by
  have hqR (D) (x : V) : (q₂.comp R) (π D x) = lift ℂ σ₂ D ((q₂.comp R) x) := by
    change q₂ (R (π D x)) = lift ℂ σ₂ D (q₂ (R x))
    rw [hR, hq₂]
  exact selected_isotypic_isometry_of_compact_normalization μ τ ρ π dagger κ₁ κ₂ σ₁ σ₂
    a hc₁ hc₂ q₁ (q₂.comp R) hq₁ hqR j hj₁ hj₂
    bμ hsμ hpμ hiμ bτ hsτ hpτ hiτ H₁ H₂ hs₁ hs₂ hn₁ hn₂ hi₁ hi₂ ha₁ ha₂ hnorm
    p₁ p₂ hp₁ hp₂ ho₁ ho₂

end ClassicalFPP.SectionThree
