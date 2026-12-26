import ClassicalFPP.SectionThreeCompactSorting
import ClassicalFPP.DeformationGramIdentity

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct InnerProductSpace Polynomial

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The projected enveloping generators of the selected irreducible
quotients have polynomial Gram coefficients. The submodules carrying the
quotient maps may vary with the parameter. No extension of their invariant
forms to the whole induced representation is required. -/
theorem exists_selected_compact_polynomial_generators
    {T K g₀ U F V : Type*} [Group K] [LieRing g₀] [LieAlgebra ℝ g₀]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (μ : Representation ℂ K U) (τ : Representation ℂ K F)
    [IsIrreducible μ] [IsIrreducible τ]
    (kV : Representation ℂ K V) [IsSemisimpleRepresentation kV]
    (bμ : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hsμ : bμ.IsSymm)
    (hpμ : ∀ u, u ≠ 0 → 0 < (bμ u u).re)
    (hiμ : ∀ k u v, bμ (μ k u) (μ k v) = bμ u v)
    (bτ : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) (hsτ : bτ.IsSymm)
    (hpτ : ∀ u, u ≠ 0 → 0 < (bτ u u).re)
    (hiτ : ∀ k u v, bτ (τ k u) (τ k v) = bτ u v)
    (hkV : ∀ k x y, ⟪kV k x, kV k y⟫_ℂ = ⟪x, y⟫_ℂ)
    (r : T → ℝ)
    (ρ : T → UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀) →ₐ[ℂ] Module.End ℂ V)
    (A B : (ℂ ⊗[ℝ] g₀) → Module.End ℂ V)
    (ha : ∀ t X, ρ t (ι ℂ X) = A X + (r t : ℂ) • B X)
    {J : T → Type*} [∀ t, AddCommGroup (J t)] [∀ t, Module ℂ (J t)]
    (κ : ∀ t, Representation ℂ K (J t)) [∀ t, IsSemisimpleRepresentation (κ t)]
    (σ : ∀ t, (ℂ ⊗[ℝ] g₀) →ₗ⁅ℂ⁆ Module.End ℂ (J t))
    (hIr : ∀ t, IsSimpleModule (jointActionAlgebra (κ t) (σ t)) (J t))
    (a : K → (ℂ ⊗[ℝ] g₀) → (ℂ ⊗[ℝ] g₀))
    (hc : ∀ t k X v, κ t k (σ t X v) = σ t (a k X) (κ t k v))
    (S : T → Subrepresentation kV)
    (q : ∀ t, (S t).toRepresentation.IntertwiningMap (κ t))
    (hj : ∀ t (v : isotypic μ kV), v.val ∈ (S t).toSubmodule)
    (hS : ∀ t D x, x ∈ (S t).toSubmodule → ρ t D x ∈ (S t).toSubmodule)
    (hq : ∀ t D (x : (S t).toSubmodule),
      q t ⟨ρ t D x, hS t D x x.property⟩ = lift ℂ (σ t) D (q t x))
    (hU : ∃ v : isotypic μ kV, v ≠ 0)
    (H : ∀ t, J t →ₗ⋆[ℂ] J t →ₗ[ℂ] ℂ)
    (hs : ∀ t, (H t).IsSymm) (hl : ∀ t, (H t).SeparatingLeft)
    (hH : ∀ t k x y, H t (κ t k x) (κ t k y) = H t x y)
    (hAdj : ∀ t D x y, H t (lift ℂ (σ t) D x) y =
      H t x (lift ℂ (σ t) (complexEnvelopingAdjoint g₀ D) y))
    (hnorm : ∀ t (u v : isotypic μ kV),
      H t (q t ⟨u, hj t u⟩) (q t ⟨v, hj t v⟩) = ⟪u.val, v.val⟫_ℂ) :
    ∃ p : ∀ t, J t →ₗ[ℂ] isotypic τ (κ t),
      (∀ t (v : isotypic τ (κ t)), p t v = v) ∧
      (∀ t x y, H t (p t x) y = H t x (p t y)) ∧
      (∀ t, Submodule.span ℂ (Set.range fun d :
        UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀) × isotypic μ kV ↦
          p t (lift ℂ (σ t) d.1 (q t ⟨d.2, hj t d.2⟩))) = ⊤) ∧
      ∀ D E (u v : isotypic μ kV), ∃ f : Polynomial ℂ, ∀ t,
        H t (p t (lift ℂ (σ t) D (q t ⟨u, hj t u⟩)))
          (p t (lift ℂ (σ t) E (q t ⟨v, hj t v⟩))) = f.eval (r t : ℂ) := by
  obtain ⟨P, hid, _, _, _, hP, p, hp, ho, hpq⟩ :=
    exists_compatible_hermitian_isotypic_projections τ kV bτ hsτ hpτ hiτ hkV S κ q H hs hl hH
  obtain ⟨R, _, _, hR, hRfix, _, rμ, _, hro, hrq⟩ :=
    exists_compatible_hermitian_isotypic_projections μ kV bμ hsμ hpμ hiμ hkV S κ q H hs hl hH
  let R₀ := R.codRestrict (isotypic μ kV) hR
  let b := (innerₛₗ (𝕜 := ℂ) (E := V)).domRestrict₁₂ (isotypic μ kV) (isotypic μ kV)
  have hbase (t : T) (u : isotypic μ kV) (x : (S t).toSubmodule) :
      H t (q t ⟨u, hj t u⟩) (q t x) = b u (R₀ x) := by
    have hu : (rμ t (q t ⟨u, hj t u⟩) : J t) = q t ⟨u, hj t u⟩ := by
      rw [hrq]
      exact congrArg (fun z : (S t).toSubmodule ↦ q t z) (Subtype.ext (hRfix u))
    calc
      _ = H t (rμ t (q t ⟨u, hj t u⟩)) (q t x) :=
        congrArg (fun z : J t ↦ H t z (q t x)) hu.symm
      _ = H t (q t ⟨u, hj t u⟩) (rμ t (q t x)) := hro t _ _
      _ = b u (R₀ x) := (congrArg (H t (q t ⟨u, hj t u⟩)) (hrq t x)).trans
        (hnorm t u (R₀ x))
  have horth (t : T) (x y : (S t).toSubmodule) :
      H t (q t ⟨P x, hP t x x.property⟩) (q t y) =
        H t (q t x) (q t ⟨P y, hP t y y.property⟩) := by
    rw [← hpq t x, ← hpq t y]
    exact ho t _ _
  have hinv (t : T) (D) (x y : (S t).toSubmodule) :
      H t (q t ⟨ρ t D x, hS t D x x.property⟩) (q t y) =
        H t (q t x) (q t ⟨ρ t (complexEnvelopingAdjoint g₀ D) y,
          hS t _ y y.property⟩) := by
    rw [hq, hq]
    exact hAdj t D _ _
  have hwp (t : T) (D) (u : isotypic μ kV) :
      (p t (lift ℂ (σ t) D (q t ⟨u, hj t u⟩)) : J t) =
        q t ⟨P (ρ t D u), hP t _ (hS t D _ (hj t u))⟩ :=
    (congrArg (fun x : J t ↦ (p t x : J t)) (hq t D ⟨u, hj t u⟩).symm).trans
      (hpq t ⟨ρ t D u, hS t D _ (hj t u)⟩)
  refine ⟨p, hp, ho, ?_, ?_⟩
  · intro t
    let j : isotypic μ kV →ₗ[ℂ] J t :=
      (q t).toLinearMap.comp ((isotypic μ kV).subtype.codRestrict (S t).toSubmodule (hj t))
    have hj₀ : ∃ u, j u ≠ 0 := by
      obtain ⟨u, hu⟩ := hU
      refine ⟨u, fun hz ↦ hu (Subtype.ext ((inner_self_eq_zero (𝕜 := ℂ)).mp ?_))⟩
      change q t ⟨u, hj t u⟩ = 0 at hz
      simpa only [hz, map_zero, LinearMap.zero_apply] using (hnorm t u u).symm
    have hjK (k : K) (u : isotypic μ kV) : κ t k (j u) ∈ j.range := by
      refine ⟨(isotypicSubrepresentation μ kV).toRepresentation k u, ?_⟩
      exact (q t).isIntertwining _ _ k ⟨u, hj t u⟩
    letI := hIr t
    have hgen := enveloping_seed_span_eq_top (κ t) (σ t) a (hc t) j hj₀ hjK
    have hsurj : Function.Surjective (p t) := fun v ↦ ⟨v.val, hp t v⟩
    change Submodule.span ℂ (Set.range ((p t) ∘ fun d :
      UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀) × isotypic μ kV ↦
        lift ℂ (σ t) d.1 (j d.2))) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, hgen, Submodule.map_top,
      LinearMap.range_eq_top.mpr hsurj]
  · intro D E u v
    obtain ⟨f, hf⟩ := deformation_projected_gram_polynomial r ρ A B ha
      (fun t ↦ (S t).toSubmodule) (fun t ↦ (q t).toLinearMap) H
      (isotypic μ kV).subtype P R₀ b hj hS hP hid horth hinv hbase D E u v
    refine ⟨f, fun t ↦ ?_⟩
    rw [hwp, hwp]
    exact (hf t).2

end ClassicalFPP.SectionThree
