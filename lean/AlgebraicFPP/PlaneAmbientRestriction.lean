import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFullReciprocity
import AlgebraicFPP.CompactRestrictionQuotient
import AlgebraicFPP.PlaneCompactEmbedding

/-! Compact reciprocity for the full determinant group and its tests. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {P : GKCoordinates A g} [hP : P.Presentation] {M : GKCoordinates B m} [hM : M.Presentation]


namespace ParityTensor
open TauCeti.Comodule

variable (N : NormalizedData P M)
    (hb : EnvelopingCoaction.PreservesBracket P.adjoint)
    (ν : PairCharacter N.parabolicData.parabolicPair)
    (Z : Representations.{0} M)
    (hν : ν.value.val = 1) (h : N.MeetsCompact)
    {K H : Type} [Group K] [Group H]
    (κ : K →* WithConv (B →ₐ[ℂ] ℂ))
    (hk : SeparatingPointFamily fun t ↦ (κ t).ofConv)
    (η : H →* WithConv (A →ₐ[ℂ] ℂ))
    (hη : SeparatingPointFamily fun t ↦ (η t).ofConv)
    (j : K →* H) (hj : ∀ k, (η (j k)).ofConv =
      (κ k).ofConv.comp N.parabolicData.compact.coordinate.toAlgHom)
local notation "S" => (N.parameterFunctor ν hb).obj Z
local notation "ev" => N.parameterEvaluation hb ν Z
local notation "r" => N.parabolicData.compact.coordinate

variable {E L : Type} [CommRing L] [HopfAlgebra ℂ L] [AddCommGroup E] [Module ℂ E]

include h hk hj hν in
/-- The vector in the positive component belongs to the image of the
restriction of a finite representation of the full compact group. -/
theorem positive_test (ψ : H →* ℤˣ) (t : H → End ℂ E)
    (w : A →ₐc[ℂ] L) (hw : Function.Surjective w)
    (hl : AlgebraicPointsSeparate L) (hr : IsLinearlyReductive.{0} L)
    (c : TauCeti.Comodule ℂ L E)
    (hom : ∀ a, ψ a = 1 → ∃ b : L →ₐ[ℂ] ℂ,
      b.comp w.toAlgHom = (η a).ofConv ∧ ∀ x, atPoint b c x = t a x) :
    AmbientRestriction j ((pointRepresentation Z.coaction).comp κ)
      ((pointRepresentation (S).coaction).comp η) (ev) ψ t := by
  intro x
  obtain ⟨n,d,f,z,hz⟩ := exists_finite_restriction_preimage w.toCoalgHom hw hl hr c x
  let _ := d
  let d' := corestrictRationalComodule w.toCoalgHom d
  let _ := d'
  let _ := c
  refine ⟨Fin n → ℂ,inferInstance,inferInstance,inferInstance,
    (pointRepresentation d).comp η,f.toLinearMap,z,full_evaluation N hb ν Z hν h κ hk η j hj d,
    ?_,hz⟩
  intro a ha v
  obtain ⟨b,he,hc⟩ := hom a ha
  have h₀ : atPoint b c (f v) = f (atPoint b d' v) :=
    atPoint_natural b f.toLinearMap f.map_coact v
  rw [hc,pairCoordinate_corestrict_atPoint,he] at h₀
  exact h₀.symm

#print axioms positive_test
end ParityTensor
end ClassicalFPP.SectionSeven
