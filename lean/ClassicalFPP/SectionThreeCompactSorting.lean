import ClassicalFPP.SectionThreeFormUniqueness
import ClassicalFPP.IsotypicProjection

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Normalization on the lowest isotypic space determines the rows of the
form on all its enveloping translates. The orthogonality used here follows
from compact invariance, including for degenerate pullback forms. -/
theorem compact_normalized_congruence_on_enveloping_span
    {A K U V V' : Type*} [Ring A] [Algebra ℂ A] [Group K]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (μ : Representation ℂ K U) [IsIrreducible μ]
    (ρ : Representation ℂ K V) (ρ' : Representation ℂ K V')
    [IsSemisimpleRepresentation ρ']
    (b : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hbs : b.IsSymm)
    (hbp : ∀ u, u ≠ 0 → 0 < (b u u).re)
    (hbi : ∀ k u v, b (μ k u) (μ k v) = b u v)
    (π : A →ₐ[ℂ] Module.End ℂ V) (π' : A →ₐ[ℂ] Module.End ℂ V')
    (dagger : A → A) (R : ρ'.IntertwiningMap ρ)
    (hR : ∀ D x, R (π' D x) = π D (R x))
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (H' : V' →ₗ⋆[ℂ] V' →ₗ[ℂ] ℂ)
    (hs : H.IsSymm) (hs' : H'.IsSymm)
    (hi : ∀ k x y, H (ρ k x) (ρ k y) = H x y)
    (hi' : ∀ k x y, H' (ρ' k x) (ρ' k y) = H' x y)
    (hAdj : ∀ D x y, H (π D x) y = H x (π (dagger D) y))
    (hAdj' : ∀ D x y, H' (π' D x) y = H' x (π' (dagger D) y))
    (hnorm : ∀ x y : isotypic μ ρ', H' x y = H (R x) (R y)) :
    ∀ x ∈ Submodule.span ℂ (Set.range fun d : A × isotypic μ ρ' ↦ π' d.1 d.2),
      ∀ y, H' x y = H (R x) (R y) := by
  let B : V' →ₗ⋆[ℂ] V' →ₗ[ℂ] ℂ := (H.comp R.toLinearMap).compl₂ R.toLinearMap
  have hBs : B.IsSymm := ⟨fun x y ↦ hs.eq (R x) (R y)⟩
  have hBi (k : K) (x y : V') : B (ρ' k x) (ρ' k y) = B x y := by
    change H (R (ρ' k x)) (R (ρ' k y)) = H (R x) (R y)
    rw [R.isIntertwining, R.isIntertwining, hi]
  have hBAdj (D : A) (x y : V') : B (π' D x) y = B x (π' (dagger D) y) := by
    change H (R (π' D x)) (R y) = H (R x) (R (π' (dagger D) y))
    rw [hR, hR, hAdj]
  obtain ⟨P, hP, ho⟩ := exists_hermitian_isotypic_projection μ ρ' b hbs hbp hbi
  have hbase (u : isotypic μ ρ') (y : V') : H' u y = B u y := by
    have h₁ := ho H' hs' hi' u y
    have h₂ := ho B hBs hBi u y
    rw [hP] at h₁ h₂
    exact h₁.trans ((hnorm u (P y)).trans h₂.symm)
  intro x hx y
  change H' x y = B x y
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨⟨D, u⟩, rfl⟩ := hx
      rw [hAdj', hBAdj, hbase]
  | zero => simp
  | add x z _ _ hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | smul c x _ hx => simp only [map_smulₛₗ, LinearMap.smul_apply, hx]

/-- A single compact projection gives the sorting Gram identity on every
regular parameter. Generation of the ambient induced representation and
orthogonality of independently specified projections are not hypotheses. -/
theorem exists_compact_sorting_gram_projection
    {A K U F V V' T : Type*} [Ring A] [Algebra ℂ A] [Group K]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (μ : Representation ℂ K U) (τ : Representation ℂ K F)
    [IsIrreducible μ] [IsIrreducible τ]
    (ρ : Representation ℂ K V) (ρ' : Representation ℂ K V')
    [IsSemisimpleRepresentation ρ']
    (bμ : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hsμ : bμ.IsSymm)
    (hpμ : ∀ u, u ≠ 0 → 0 < (bμ u u).re)
    (hiμ : ∀ k u v, bμ (μ k u) (μ k v) = bμ u v)
    (bτ : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) (hsτ : bτ.IsSymm)
    (hpτ : ∀ u, u ≠ 0 → 0 < (bτ u u).re)
    (hiτ : ∀ k u v, bτ (τ k u) (τ k v) = bτ u v)
    (regular : Set T)
    (π : T → A →ₐ[ℂ] Module.End ℂ V) (π' : T → A →ₐ[ℂ] Module.End ℂ V')
    (dagger : A → A) (R : T → ρ'.IntertwiningMap ρ)
    (hR : ∀ t ∈ regular, ∀ D x, R t (π' t D x) = π t D (R t x))
    (H : T → V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (H' : T → V' →ₗ⋆[ℂ] V' →ₗ[ℂ] ℂ)
    (hs : ∀ t ∈ regular, (H t).IsSymm) (hs' : ∀ t ∈ regular, (H' t).IsSymm)
    (hi : ∀ t ∈ regular, ∀ k x y, H t (ρ k x) (ρ k y) = H t x y)
    (hi' : ∀ t ∈ regular, ∀ k x y, H' t (ρ' k x) (ρ' k y) = H' t x y)
    (hAdj : ∀ t ∈ regular, ∀ D x y, H t (π t D x) y = H t x (π t (dagger D) y))
    (hAdj' : ∀ t ∈ regular, ∀ D x y, H' t (π' t D x) y = H' t x (π' t (dagger D) y))
    (hnorm : ∀ t ∈ regular, ∀ x y : isotypic μ ρ', H' t x y = H t (R t x) (R t y)) :
    ∃ P : ρ'.IntertwiningMap (isotypicSubrepresentation τ ρ').toRepresentation,
      (∀ x : isotypic τ ρ', P x = x) ∧
      ∀ t ∈ regular, ∀ D E (u v : isotypic μ ρ'),
        H' t (P (π' t D u)) (P (π' t E v)) =
          H t (R t (P (π' t D u))) (R t (P (π' t E v))) := by
  obtain ⟨P, hP, ho⟩ := exists_hermitian_isotypic_projection τ ρ' bτ hsτ hpτ hiτ
  refine ⟨P, hP, ?_⟩
  intro t ht D E u v
  let B : V' →ₗ⋆[ℂ] V' →ₗ[ℂ] ℂ :=
    ((H t).comp (R t).toLinearMap).compl₂ (R t).toLinearMap
  have hBs : B.IsSymm := ⟨fun x y ↦ (hs t ht).eq (R t x) (R t y)⟩
  have hBi (k : K) (x y : V') : B (ρ' k x) (ρ' k y) = B x y := by
    change H t (R t (ρ' k x)) (R t (ρ' k y)) = H t (R t x) (R t y)
    rw [(R t).isIntertwining, (R t).isIntertwining, hi t ht]
  have hcong := compact_normalized_congruence_on_enveloping_span μ ρ ρ'
    bμ hsμ hpμ hiμ (π t) (π' t) dagger (R t) (hR t ht) (H t) (H' t)
    (hs t ht) (hs' t ht) (hi t ht) (hi' t ht) (hAdj t ht) (hAdj' t ht) (hnorm t ht)
  have hx : π' t D u ∈ Submodule.span ℂ
      (Set.range fun d : A × isotypic μ ρ' ↦ π' t d.1 d.2) :=
    Submodule.subset_span ⟨(D, u), rfl⟩
  have h₁ := ho (H' t) (hs' t ht) (hi' t ht) (π' t D u) (P (π' t E v))
  have h₂ := ho B hBs hBi (π' t D u) (P (π' t E v))
  rw [hP] at h₁ h₂
  exact h₁.trans ((hcong _ hx _).trans h₂.symm)

/-- On a selected irreducible module, projected enveloping translates of
any nonzero lowest-type embedding span the full detecting isotypic space.
Thus the spanning families used at equality are specified by the actual
Lie and compact actions. -/
theorem exists_selected_isotypic_enveloping_generators
    {K g U F J : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup U] [Module ℂ U]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup J] [Module ℂ J]
    (μ : Representation ℂ K U) (τ : Representation ℂ K F) [IsIrreducible τ]
    (κ : Representation ℂ K J) [IsSemisimpleRepresentation κ]
    (σ : g →ₗ⁅ℂ⁆ Module.End ℂ J) [IsSimpleModule (jointActionAlgebra κ σ) J]
    (a : K → g → g) (hc : ∀ k X v, κ k (σ X v) = σ (a k X) (κ k v))
    (j : μ.IntertwiningMap κ) (hj : j ≠ 0)
    (bτ : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) (hsτ : bτ.IsSymm)
    (hpτ : ∀ u, u ≠ 0 → 0 < (bτ u u).re)
    (hiτ : ∀ k u v, bτ (τ k u) (τ k v) = bτ u v) :
    ∃ P : κ.IntertwiningMap (isotypicSubrepresentation τ κ).toRepresentation,
      (∀ x : isotypic τ κ, P x = x) ∧
      Submodule.span ℂ (Set.range fun d : UniversalEnvelopingAlgebra ℂ g × U ↦
        P (lift ℂ σ d.1 (j d.2))) = ⊤ := by
  obtain ⟨P, hP, _⟩ := exists_hermitian_isotypic_projection τ κ bτ hsτ hpτ hiτ
  have hnonzero : ∃ u, j u ≠ 0 := by
    by_contra h
    apply hj
    ext u
    exact not_ne_iff.mp (not_exists.mp h u)
  have hgen := enveloping_seed_span_eq_top κ σ a hc j.toLinearMap hnonzero
    (fun k u ↦ ⟨μ k u, j.isIntertwining _ _ k u⟩)
  change Submodule.span ℂ (Set.range fun d : UniversalEnvelopingAlgebra ℂ g × U ↦
    lift ℂ σ d.1 (j d.2)) = ⊤ at hgen
  have hsurj : Function.Surjective P := fun x ↦ ⟨x.val, hP x⟩
  refine ⟨P, hP, ?_⟩
  change Submodule.span ℂ (Set.range (P.toLinearMap ∘
    fun d : UniversalEnvelopingAlgebra ℂ g × U ↦ lift ℂ σ d.1 (j d.2))) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, hgen, Submodule.map_top,
    LinearMap.range_eq_top.mpr hsurj]

end ClassicalFPP.SectionThree
