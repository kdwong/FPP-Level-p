import ClassicalFPP.SectionSixCompactSubquotient
import ClassicalFPP.GoodRangeUnitaryReflection
import ClassicalFPP.SeparatingPointRestriction
import ClassicalFPP.SelectedLowestTypeNormalization
import ClassicalFPP.InducedSesquilinear

/-! Normalization on the entire lowest isotypic space of a pair subquotient. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g₀ K V : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g₀] [LieAlgebra ℝ g₀]
  [Group K] [AddCommGroup V] [Module ℂ V]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] g₀)} [P.Presentation]
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))

variable {γ : PairConjugation P} {J : Representations.{0} P}

theorem form_at_real_points (hfixed : ∀ k, γ.coordinate.point (κ k) = κ k)
    (F : J.InvariantHermitianForm γ) (k : K) (x y : J.V) :
    F.toForm (((pointRepresentation J.coaction).comp κ) k x)
      (((pointRepresentation J.coaction).comp κ) k y) = F.toForm x y := by
  have h := F.compactInvariant (κ k) x y
  rw [hfixed] at h
  exact h

theorem form_adjoint
    (hreal : ∀ z, γ.lie z = complexificationConjugation g₀ z)
    (F : J.InvariantHermitianForm γ) (a : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀))
    (x y : J.V) : F.toForm (lift ℂ J.action a x) y =
      F.toForm x (lift ℂ J.action (complexEnvelopingAdjoint g₀ a) y) := by
  refine sesquilinear_envelopingAdjoint_of_real_invariance J.action J.action F.toForm ?_ a x y
  intro Y v w
  rw [F.lieInvariant, hreal, complexificationConjugation_tmul, map_one, map_neg, neg_add_cancel]

/-- The scalar relating the two restrictions to the lowest type is real
and nonzero. Rescaling preserves invariance for the algebraic pair. -/
theorem normalized_pair_form
    {L : Type} [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]
    (hfixed : ∀ k, γ.coordinate.point (κ k) = κ k)
    (μ : Representation ℂ K L) [IsIrreducible μ]
    (ρ : Representation ℂ K V) [IsSemisimpleRepresentation ρ]
    [IsSemisimpleRepresentation ((pointRepresentation J.coaction).comp κ)]
    {π : (ℂ ⊗[ℝ] g₀) →ₗ⁅ℂ⁆ Module.End ℂ V}
    (Q : QuotientDomain μ ρ ((pointRepresentation J.coaction).comp κ) π J.action)
    (hm : Module.finrank ℂ (μ.IntertwiningMap ρ) = 1)
    (ho : Occurs μ ((pointRepresentation J.coaction).comp κ))
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hs : B.IsSymm) (hp : ∀ v ≠ 0, 0 < (B v v).re)
    (hi : ∀ k x y, B (ρ k x) (ρ k y) = B x y)
    (F : J.InvariantHermitianForm γ) (hn : F.toForm.Nondegenerate) :
    ∃ H : J.InvariantHermitianForm γ, H.toForm.SeparatingLeft ∧
      ∀ v w : isotypic μ ρ,
        H.toForm (Q.q ⟨v, Q.contains v⟩) (Q.q ⟨w, Q.contains w⟩) = B v.val w.val := by
  let : InnerProductSpace.Core ℂ V := positiveHermitianCore B hs hp
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore inferInstance
  have hinner (x y : V) : inner ℂ x y = B x y := rfl
  obtain ⟨f, hf⟩ := ho
  obtain ⟨_, r, hr, he⟩ := exists_normalized_selected_lowest_type
    μ ρ _ hm (by simpa only [hinner] using hi) Q.N Q.q Q.surj f hf
    F.toForm F.hermitian hn (form_at_real_points κ hfixed F)
  let H : J.InvariantHermitianForm γ :=
    { toForm := (r : ℂ) • F.toForm
      hermitian := by
        constructor
        intro x y
        change (starRingEnd ℂ) ((r : ℂ) * F.toForm x y) = (r : ℂ) * F.toForm y x
        have h : (starRingEnd ℂ) (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
        rw [map_mul, h, F.hermitian.eq]
      lieInvariant := fun X v w ↦ congrArg (fun z : ℂ ↦ (r : ℂ) * z) (F.lieInvariant X v w)
      compactInvariant := fun k v w ↦ congrArg (fun z : ℂ ↦ (r : ℂ) * z) (F.compactInvariant k v w) }
  refine ⟨H, ?_, fun v w ↦ he v w⟩
  intro v hv
  apply hn.1 v
  intro w
  have h : (r : ℂ) * F.toForm v w = 0 := hv w
  exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hr)

end ClassicalFPP.SectionSix
