import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCompactChange
import AlgebraicFPP.PlaneOrientationNormalized
import ClassicalFPP.OrdinaryCharacterDescent
import AlgebraicFPP.Symplectic.QuaternionicPositiveEvaluation

/-! Ordinary induction for nested flags and a character constant on each coarse block. -/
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
open private ClassicalFPP.SectionFive.halfDensity_of_nested_projections
  from ClassicalFPP.SectionFiveQuaternionicRelativeStage
open private ClassicalFPP.SectionFive.staged_evaluation_at_zero
  from AlgebraicFPP.Symplectic.QuaternionicPositiveEvaluation

variable {C q : Type} [CommRing C] [HopfAlgebra ℂ C] [LieRing q] [LieAlgebra ℂ q]
  {Q : GKCoordinates C q} [hQ : Q.Presentation]
  (F : NormalizedData P M) (O : NormalizedData P Q) (I : NormalizedData Q M)
local notation "pF" => F.parabolicData.parabolic
local notation "pO" => O.parabolicData.parabolic
local notation "pI" => I.parabolicData.parabolic

/-- The fine parabolic is the inverse image of the relative parabolic.
The retraction to the Levi and the compact restriction both compose. -/
structure FlagRefinement where
  lift : q →ₗ⁅ℂ⁆ pO
  retract : O.parabolicData.projection.comp lift = LieHom.id
  compact : ((pO).incl.comp lift).comp Q.inclusion = O.parabolicData.ambientPair.inclusion
  action : (((pO).incl.comp lift).toLinearMap.rTensor C).comp Q.adjoint.coact =
    O.parabolicData.ambientPair.adjoint.coact.comp ((pO).incl.comp lift).toLinearMap
  sub : pF ≤ pO
  fibre : ∀ x : pO, O.parabolicData.projection x ∈ pI ↔ x.val ∈ pF
  factors : ∀ (x : pF) (y : pI), O.parabolicData.projection (LieSubalgebra.inclusion sub x) = y.val →
    F.parabolicData.projection x = I.parabolicData.projection y
  restrict : I.parabolicData.compact.coordinate.comp O.parabolicData.compact.coordinate =
    F.parabolicData.compact.coordinate
  grading : pO
  radical : LinearMap.range O.parabolicData.radicalEmbedding = positiveAdjointSpace grading.val
  outer : O.MeetsCompact
  inner : I.MeetsCompact

namespace FlagRefinement
variable {F O I} (R : FlagRefinement F O I)
abbrev inc := LieSubalgebra.inclusion R.sub
private def toSub {V W : Type} [LieRing V] [LieRing W] [LieAlgebra ℂ V] [LieAlgebra ℂ W]
    (f : V →ₗ⁅ℂ⁆ W) (S : LieSubalgebra ℂ W) (hf : ∀ v, f v ∈ S) :
    V →ₗ⁅ℂ⁆ S where
  toFun x := ⟨f x,hf x⟩
  map_add' x y := Subtype.ext (map_add f x y)
  map_smul' a x := Subtype.ext (map_smul f a x)
  map_lie' := fun {x y} ↦ Subtype.ext (f.map_lie x y)
def down : pF →ₗ⁅ℂ⁆ pI :=
  toSub (O.parabolicData.projection.comp R.inc) (pI) (fun v ↦
    (R.fibre (R.inc v)).mpr v.property)
def up : pI →ₗ⁅ℂ⁆ pF :=
  toSub (((pO).incl.comp R.lift).comp (pI).incl) (pF) (fun w ↦ by
    apply (R.fibre (R.lift w.val)).mp
    rw [show O.parabolicData.projection (R.lift w.val) = w.val from DFunLike.congr_fun R.retract w.val]
    exact w.property)

theorem split (w : pI) : R.down (R.up w) = w :=
  Subtype.ext (DFunLike.congr_fun R.retract w.val)

theorem kernel (v : pO) (hv : O.parabolicData.projection v = 0) :
    ∃ u : pF, R.inc u = v :=
  ⟨⟨v.val,(R.fibre v).mp (by rw [hv]; exact (pI).zero_mem)⟩, Subtype.ext rfl⟩

variable [FiniteDimensional ℂ g] [FiniteDimensional ℂ q]

theorem density (w : pF) : F.halfDensity.differential w =
    O.halfDensity.differential (R.inc w) + I.halfDensity.differential (R.down w) :=
  ClassicalFPP.SectionFive.halfDensity_of_nested_projections F O I R.inc R.down R.up
    (fun _ _ e ↦ Subtype.ext (congrArg (fun z : pO ↦ z.val) e)) (fun _ ↦ rfl) R.split
    (fun v ↦ (R.factors v _ rfl).symm) R.kernel w

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

theorem induction (hb : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hc : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (Z : Representations.{0} M)
    (ν : PairCharacter F.parabolicData.parabolicPair)
    (χ : PairCharacter O.parabolicData.parabolicPair)
    (hν : ν.value.val = 1) (hχ : χ.value.val = 1)
    (agree : ∀ x : pF, χ.differential (R.inc x) = ν.differential x) :
    O.StagedEvaluation I hb hc χ (zeroTwist I) Z F ν := by
  have hr : I.parabolicData.compact.coordinate.toCoalgHom.toLinearMap.comp
      O.parabolicData.compact.coordinate.toCoalgHom.toLinearMap =
        F.parabolicData.compact.coordinate.toCoalgHom.toLinearMap :=
    LinearMap.ext (fun x ↦ DFunLike.congr_fun R.restrict x)
  exact (ClassicalFPP.SectionFive.staged_evaluation_at_zero O I hb hc χ (zeroTwist I) Z F ν
    R.lift R.retract R.compact R.action R.inc rfl
    ⟨R.down,R.up,rfl,LieHom.ext (fun _ ↦ Subtype.ext rfl),
     LieHom.ext (fun x ↦ R.factors x _ rfl),R.kernel,R.density,R.inner.1⟩
     hr agree (fun _ ↦ rfl) (O.character_zero_on_radical R.grading R.radical)
     hν rfl hχ R.outer.1).1

#print axioms induction
end FlagRefinement
end ClassicalFPP.SectionSeven
