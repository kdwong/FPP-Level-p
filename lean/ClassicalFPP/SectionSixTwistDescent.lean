import ClassicalFPP.CompactMultiplicityOneSubquotients
import ClassicalFPP.SectionSixTwist

/-! Invariance under the twist on the selected factor. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open CategoryTheory Representations
variable {B g : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] {θ : g ≃ₗ⁅ℂ⁆ g} {X Y : Representations.{0} P}

/-- The selected constituent of a twist-invariant standard module is
twist-invariant provided the selecting compact type has multiplicity one.
The argument applies to subquotients in an arbitrary ordering. -/
theorem TwistInvariant.selected
    (hX : TwistInvariant X θ)
    (hB : AlgebraicPointsSeparate B)
    (hred : IsLinearlyReductive.{0} B)
    (hθ : ∀ d, θ (P.inclusion d) = P.inclusion d)
    (hY : Y.IsIrreducible) (hsub : Representations.IsSubquotient Y X)
    {L : Type} [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]
    (c : TauCeti.Comodule ℂ B L)
    (hs : letI := c; ∀ N : TauCeti.Subcomodule ℂ B L, N = ⊥ ∨ N = ⊤)
    (ho : letI := c; letI := Y.coaction
      ∃ f : TauCeti.Comodule.Hom ℂ B L Y.V, f.toLinearMap ≠ 0)
    (hm : letI := c; letI := X.coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ B L X.V) = 1) :
    TwistInvariant Y θ := by
  obtain ⟨M, i, q, hi, hq⟩ := hsub
  have hM := hX.covariance.submodule i hi
  have hC := hM.quotient q hq
  let M' := twistedPair hB hθ hM
  let Y' := twistedPair hB hθ hC
  have hM' : M'.coaction = M.coaction := twistedPair_coaction hB hθ hM
  have hY' : Y'.coaction = Y.coaction := twistedPair_coaction hB hθ hC
  obtain ⟨T, hK, hT⟩ := hX
  let j₀ := T.toLinearMap.comp (linearMap i)
  let j : M' ⟶ X := ofMap j₀ (by
    constructor
    · intro x v
      change T (linearMap i (M.action (θ x) v)) = X.action x (T (linearMap i v))
      exact (congrArg T ((morphism_intertwines i).1 (θ x) v)).trans (hT x _)
    · have h : X.coact.comp (linearMap i) =
          ((linearMap i).rTensor B).comp M.coact := (morphism_intertwines i).2
      unfold Representations.coact
      rw [hM']
      change X.coact.comp (T.toLinearMap.comp (linearMap i)) =
        ((T.toLinearMap.comp (linearMap i)).rTensor B).comp M.coact
      rw [← LinearMap.comp_assoc, hK, LinearMap.comp_assoc, h, ← LinearMap.comp_assoc,
        LinearMap.rTensor_comp])
  let p₀ := linearMap q
  let p : M' ⟶ Y' := ofMap p₀ ⟨fun x v ↦
    (morphism_intertwines q).1 (θ x) v, by
      unfold Representations.coact
      rw [hM',hY']
      exact (morphism_intertwines q).2⟩
  have hsub' : Representations.IsSubquotient Y' X :=
    ⟨M', j, p, T.injective.comp hi, hq⟩
  obtain ⟨e⟩ := nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
    hB hred (twistedPair_irreducible hB hθ hC hY) hY hsub' ⟨M, i, q, hi, hq⟩
    c hs (by rw [hY']; exact ho) ho hm
  let f := linearMap e.hom
  let g := linearMap e.inv
  have hf := congrArg linearMap e.inv_hom_id
  have hg := congrArg linearMap e.hom_inv_id
  let U : Y.V ≃ₗ[ℂ] Y.V := LinearEquiv.ofLinearMap f g hf hg
  have h := (morphism_intertwines e.hom).2
  unfold Representations.coact at h
  rw [hY'] at h
  exact ⟨U, h, (morphism_intertwines e.hom).1⟩

end ClassicalFPP.SectionSix
