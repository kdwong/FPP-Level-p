import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFlagRefinement

/-! Normalized induction in stages with two nonzero continuous parameters. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {P : GKCoordinates A g} [hP : P.Presentation] {M : GKCoordinates B m} [hM : M.Presentation]
open LieAlgebra ClassicalFPP.SectionSeven.Orientation
open private ClassicalFPP.SectionFive.inverse_pullback_character
  from AlgebraicFPP.Symplectic.QuaternionicPositiveEvaluation

variable {C q : Type} [CommRing C] [HopfAlgebra ℂ C] [LieRing q] [LieAlgebra ℂ q]
  {Q : GKCoordinates C q} [hQ : Q.Presentation]
  (F : NormalizedData P M) (O : NormalizedData P Q) (I : NormalizedData Q M)
local notation "pF" => F.parabolicData.parabolic
local notation "pO" => O.parabolicData.parabolic
local notation "pI" => I.parabolicData.parabolic


namespace FlagRefinement
variable {F O I} (R : FlagRefinement F O I)

theorem relative_character (I : NormalizedData Q M) (H : pF)
    (hr : LinearMap.range F.parabolicData.radicalEmbedding = positiveAdjointSpace H.val)
    (hs : Function.Surjective F.parabolicData.projection)
    (ν κ : PairCharacter F.parabolicData.parabolicPair)
    (hν : ν.value.val = 1) (hκ : κ.value.val = 1) :
    ∃ ξ : PairCharacter I.parabolicData.parabolicPair, ξ.value.val = 1 ∧
      ∀ (X : I.parabolicData.parabolic) (Y : pF), I.parabolicData.projection X = F.parabolicData.projection Y →
        ξ.differential X + κ.differential Y = ν.differential Y := by
  obtain ⟨γ,hg,he⟩ := PairCharacter.exists_quotient F.parabolicData.projection hs
    F.parabolicData.projection_inclusion F.parabolicData.projection_adjoint ν κ hκ
    (fun Y hy ↦ (F.character_zero_on_radical H hr ν.differential Y hy).trans
      (F.character_zero_on_radical H hr κ.differential Y hy).symm)
  refine ⟨γ.pullbackAlong I.parabolicData.projection I.parabolicData.projection_inclusion
    I.parabolicData.projection_adjoint,(congrArg GroupLike.val hg).trans hν,?_⟩
  intro X Y h
  change γ.differential (I.parabolicData.projection X) + _ = _
  rw [h,he]

variable [FiniteDimensional ℂ g] [FiniteDimensional ℂ q]
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

theorem stages (hb : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hc : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (Z : Representations.{0} M)
    (ν : PairCharacter F.parabolicData.parabolicPair)
    (χ : PairCharacter O.parabolicData.parabolicPair)
    (ξ : PairCharacter I.parabolicData.parabolicPair)
    (hν : ν.value.val = 1) (hχ : χ.value.val = 1) (hξ : ξ.value.val = 1)
    (agree : ∀ x : pF, ξ.differential (R.down x) + χ.differential (R.inc x) = ν.differential x) :
    O.StagedEvaluation I hb hc χ ξ Z F ν := by
  have hr : I.parabolicData.compact.coordinate.toCoalgHom.toLinearMap.comp
      O.parabolicData.compact.coordinate.toCoalgHom.toLinearMap =
        F.parabolicData.compact.coordinate.toCoalgHom.toLinearMap :=
    LinearMap.ext (fun x ↦ DFunLike.congr_fun R.restrict x)
  have hi : R.lift.comp Q.inclusion = O.parabolicData.parabolicPair.inclusion :=
    LieHom.ext fun D ↦ Subtype.ext ((DFunLike.congr_fun R.compact D).trans
      (DFunLike.congr_fun O.parabolicData.parabolic_inclusion D).symm)
  let : Module.Flat ℂ C :=
    @Module.Flat.of_free ℂ C _ _ _ (Module.Free.of_divisionRing ℂ C)
  have hi' := rTensor_colinear_of_injective_factor
    (pO).incl.toLinearMap Subtype.val_injective R.lift.toLinearMap
    ((pO).incl.comp R.lift).toLinearMap Q.adjoint.coact
    O.parabolicData.parabolicPair.adjoint.coact O.parabolicData.ambientPair.adjoint.coact
    rfl O.parabolicData.parabolic_adjoint R.action
  obtain ⟨ψ,hψ,hψd⟩ := ClassicalFPP.SectionFive.inverse_pullback_character Q O.parabolicData.parabolicPair
    R.lift hi hi' O.halfDensity χ O.compact_trivial hχ
  refine O.stagedEvaluation_of_nested_parabolics I hb hc χ ξ Z F ν
    R.lift R.retract R.compact R.action R.inc R.down R.up rfl rfl
    (LieHom.ext fun _ ↦ Subtype.ext rfl) (LieHom.ext fun x ↦ R.factors x _ rfl)
    R.kernel hr ?_ ?_ ψ hψ hψd hν hξ hχ R.outer.1 R.inner.1
  · intro x
    rw [R.density,←agree]
    abel
  intro X hx
  rw [O.character_zero_on_radical R.grading R.radical _ _ hx,
    O.character_zero_on_radical R.grading R.radical _ _ hx,add_zero]

#print axioms relative_character
#print axioms stages
end FlagRefinement
end ClassicalFPP.SectionSeven
