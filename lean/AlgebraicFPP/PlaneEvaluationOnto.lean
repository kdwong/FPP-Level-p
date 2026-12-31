import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCompactChange
import AlgebraicFPP.CompactRestrictionQuotient
import ClassicalFPP.PairCoordinateTransport

/-! Evaluation of ordinary induction with arbitrary compact-admissible coefficient. -/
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

include hν h in
theorem evaluation_onto (hs : Function.Surjective (r)) : Function.Surjective (ev) := by
  intro z
  obtain ⟨k,c,f,v,hv⟩ := exists_finite_restriction_preimage (r).toCoalgHom hs hM.separates
    hM.linearReductivity Z.coaction z
  let _ := c
  let _ := Z.coaction
  let _ := (S).coaction
  let _ := corestrictRationalComodule (r).toCoalgHom c
  obtain ⟨b,hb'⟩ := (N.parameterEvaluationFixedFibre_bijective hb ν Z c hν
    (N.compactEvaluation_bijective hb ν Z h.1 h.2 c)).2 f
  exact ⟨b v,(N.parameterEvaluationFixedFibre_apply hb ν Z c hν b v).symm.trans
    ((DFunLike.congr_fun hb' v).trans hv)⟩

#print axioms evaluation_onto
end ParityTensor
end ClassicalFPP.SectionSeven
