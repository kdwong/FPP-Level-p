import ClassicalFPP.CartanOrdinaryPointReciprocity
import ClassicalFPP.CharacterIntertwining
import ClassicalFPP.SectionEightTwistedAreas

/-! The two compact multiplicity calculations in Lemma 8.1. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv Representation
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionEight
open CartanPair Areas
open scoped Matrix

variable {A₀ B g₀ l : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {M : GKCoordinates B l} [M.Presentation]
  (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)
  {K : Type} [Group K] (κ : K →* WithConv (B →ₐ[ℂ] ℂ))
  {V : Type} [AddCommGroup V] [Module ℂ V]


/-- The inducing line has multiplicity one, independently of the split parameter.
Evaluation at the identity fixes its normalization. -/
theorem character_reciprocity
    (hκ : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : N.parabolicData.parabolic, x.val ∈ P.k →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (ξ : PairCharacter N.parabolicData.parabolicPair) (hξ : (ξ.value : B) = 1)
    (Z : Representations M) (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) V)
    (hd : Module.finrank ℂ V = 1) (b : V ≃ₗ[ℂ] Z.V)
    (hb : ∀ k v, b (inducingRestriction N κ c k v) = pointRepresentation Z.coaction (κ k) (b v)) :
    let X := (N.parameterFunctor ξ P.preservesBracket).obj Z
    letI := c
    letI := X.coaction
    Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) V X.V) = 1 ∧
    ∃ j : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) V X.V, ∀ v,
      N.parameterEvaluation P.preservesBracket ξ Z (j v) = b v := by
  intro X
  letI := c
  letI := X.coaction
  obtain ⟨E,hE⟩ := ordinaryPointReciprocity N κ hκ hA hspan hinter ξ hξ Z c
  let a : (inducingRestriction N κ c).IntertwiningMap ((pointRepresentation Z.coaction).comp κ) :=
    ⟨b.toLinearMap,fun k ↦ LinearMap.ext (hb k)⟩
  refine ⟨E.finrank_eq.trans (finrank_character_intertwining hd b hb),E.symm a,fun v ↦ ?_⟩
  rw [← hE,E.apply_symm_apply]
  rfl

/-- The multiplicity space of the twisted exterior square consists of
one area functional on each two-dimensional plane. -/
theorem exterior_reciprocity
    (hκ : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : N.parabolicData.parabolic, x.val ∈ P.k →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (ξ : PairCharacter N.parabolicData.parabolicPair) (hξ : (ξ.value : B) = 1)
    (Z : Representations M) (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) V)
    {r δ : ℕ} (hδ : δ ≤ 1) (ρ : K → Matrix (Index r δ) (Index r δ) ℂ)
    (hρ : ∀ U, U ∈ Set.range ρ ↔ Uᴴ * U = 1 ∧ Centralizes U)
    (χ : K → ℂ) (e : V ≃ₗ[ℂ] alternating (Index r δ)) (b : Z.V ≃ₗ[ℂ] ℂ)
    (he : ∀ k v, e (inducingRestriction N κ c k v) = χ k • wedge (ρ k) (e v))
    (hb : ∀ k w, b (pointRepresentation Z.coaction (κ k) w) = χ k * b w)
    (hχ : ∀ k, χ k ≠ 0) :
    let X := (N.parameterFunctor ξ P.preservesBracket).obj Z
    letI := c
    letI := X.coaction
    ∃ T : (Fin r → ℂ) ≃ₗ[ℂ] TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) V X.V,
      ∀ y v, b (N.parameterEvaluation P.preservesBracket ξ Z (T y v)) = areaDual δ y (e v) := by
  intro X
  letI := c
  letI := X.coaction
  obtain ⟨E,hE⟩ := ordinaryPointReciprocity N κ hκ hA hspan hinter ξ hξ Z c
  let L := twistedEquiv (τ := inducingRestriction N κ c)
    (σ := (pointRepresentation Z.coaction).comp κ) hδ ρ hρ χ e b he hb hχ
  refine ⟨L.trans E.symm,fun y v ↦ ?_⟩
  rw [LinearEquiv.trans_apply,← hE,E.apply_symm_apply]
  exact twistedEquiv_apply (τ := inducingRestriction N κ c)
    (σ := (pointRepresentation Z.coaction).comp κ) hδ ρ hρ χ e b he hb hχ y v

end ClassicalFPP.SectionEight
