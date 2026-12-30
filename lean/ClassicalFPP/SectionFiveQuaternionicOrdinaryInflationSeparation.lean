import ClassicalFPP.SectionFiveQuaternionicOrdinaryCoefficientSeparation
import ClassicalFPP.SectionFiveQuaternionicOrdinaryRadicalTrace
import ClassicalFPP.EnvelopingActionScalarShift

/-! Separation of the actual normalized parabolic coefficient, by the Section 4 scalar-shift theorem. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

attribute [local instance] LieRing.ofAssociativeRing
universe u

/-- The enveloping action of normalized inflation, on the original
coefficient space. -/
def ordinaryInflatedEnvelopingAction
    {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {M : GKCoordinates B l} [M.Presentation]
    (N : OrdinaryInduction.NormalizedData P M) (Z : Representations.{u} M) :
    UniversalEnvelopingAlgebra ℂ N.parabolicData.parabolic →ₐ[ℂ] Module.End ℂ Z.V :=
  UniversalEnvelopingAlgebra.lift ℂ ((N).inflationFunctor.obj Z).action

private theorem ordinaryInflation_action
    {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {M : GKCoordinates B l} [M.Presentation]
    (N : OrdinaryInduction.NormalizedData P M) (Z : Representations.{u} M)
    (X : N.parabolicData.parabolic) (v : Z.V) :
    ((N).inflationFunctor.obj Z).action X v =
      Z.action (N.parabolicData.projection X) v + N.halfDensity.differential X • v := by
  change (pairCharacterTwist N.halfDensity
    ((Representations.restrictLieFunctor N.parabolicData.projection
      N.parabolicData.projection_inclusion N.parabolicData.projection_adjoint).obj Z)).action X v = _
  rw [pairCharacterTwist_action]
  rfl

private theorem ordinaryInflation_envelopingRange
    {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {M : GKCoordinates B l} [M.Presentation]
    (N : OrdinaryInduction.NormalizedData P M) (Z : Representations.{u} M)
    (hp : Function.Surjective N.parabolicData.projection) :
    (UniversalEnvelopingAlgebra.lift ℂ Z.action).range ≤
      (ordinaryInflatedEnvelopingAction N Z).range := by
  classical
  change (UniversalEnvelopingAlgebra.lift ℂ Z.action).range ≤
    (UniversalEnvelopingAlgebra.lift ℂ ((N).inflationFunctor.obj Z).action).range
  choose i hi using hp
  apply envelopingRange_le_of_scalarShift Z.action ((N).inflationFunctor.obj Z).action
    i (fun Y ↦ N.halfDensity.differential (i Y))
  intro Y
  apply LinearMap.ext
  intro v
  rw [LinearMap.sub_apply, Module.algebraMap_end_apply]
  have ha := ordinaryInflation_action N Z (i Y) v
  have hp := congrArg (fun X : l ↦ Z.action X v) (hi Y)
  have he := ha.trans (congrArg (fun w : Z.V ↦ w + N.halfDensity.differential (i Y) • v) hp)
  exact ((congrArg (fun w : Z.V ↦ w - N.halfDensity.differential (i Y) • v) he).trans
    (add_sub_cancel_right _ _)).symm

/-- Vanishing of all enveloping translates of the functional at a vector
forces that vector to vanish, for the normalized inflated coefficient. -/
def ordinaryInflatedCoefficientSeparatesAt
    {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {M : GKCoordinates B l} [M.Presentation]
    (N : OrdinaryInduction.NormalizedData P M) (Z : Representations.{u} M)
    (F : Module.Dual ℂ Z.V) (v : Z.V) : Prop :=
  (∀ u : UniversalEnvelopingAlgebra ℂ N.parabolicData.parabolic,
    F (ordinaryInflatedEnvelopingAction N Z u v) = 0) → v = 0

private theorem ordinaryInflation_separates_of_levi
    {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {M : GKCoordinates B l} [M.Presentation]
    (N : OrdinaryInduction.NormalizedData P M) (Z : Representations.{u} M)
    (hp : Function.Surjective N.parabolicData.projection) (F : Module.Dual ℂ Z.V)
    (hsep : ∀ v, (∀ u : UniversalEnvelopingAlgebra ℂ l,
      F (UniversalEnvelopingAlgebra.lift ℂ Z.action u v) = 0) → v = 0)
    (v : Z.V) : ordinaryInflatedCoefficientSeparatesAt N Z F v := by
  intro hv
  apply hsep v
  intro u
  obtain ⟨w, hw⟩ := (ordinaryInflation_envelopingRange N Z hp) ⟨u, rfl⟩
  exact (congrArg (fun T : Module.End ℂ Z.V ↦ F (T v)) hw).symm.trans (hv w)

namespace SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
attribute [local irreducible] quaternionicResidualOrdinarySymmetricCoefficient
  quaternionicResidualOrdinaryFullCoefficientCoordinates

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "d" => quaternionicResidualRegularParameters s
local notation "Hₛ" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d
local notation "R" => quaternionicResidualOrdinaryRelativeData s m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) := isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

private theorem normalized_relative : (N).parabolicData = R := rfl
attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData

/-- The actual normalized inducing projection is onto the full original Levi. -/
theorem quaternionicOrdinaryProjection_surjective : Function.Surjective (N).parabolicData.projection := by
  have he := congrArg (fun T : RelativeNormalizedInductionData (P).pairCoordinates M ↦
    Function.Surjective T.projection) (normalized_relative s m)
  apply he.mpr
  change Function.Surjective (quaternionicResidualOrdinaryLeviProjection s m d)
  intro Y
  exact ⟨⟨Y.val, adjointCentralizer_le_nonnegative Hₛ Y.property⟩,
    quaternionicResidualOrdinaryLeviProjection_left s m d Y⟩


/-- The already proved coefficient separation survives actual normalized
inflation to the original parabolic. This is the Section 4 scalar-shift
enveloping-range argument applied to the prescribed projection. -/
theorem quaternionicOrdinaryInflatedFirstCoefficient_separates
    (lam : Weight s) (x : Fin s → ℝ)
    (v : (quaternionicResidualOrdinarySymmetricCoefficient s m lam).V) :
    let Z' := pairCharacterTwist (quaternionicResidualOrdinaryLeviParameters s m lam x)
      (quaternionicResidualOrdinarySymmetricCoefficient s m lam)
    ordinaryInflatedCoefficientSeparatesAt N Z'
      (quaternionicResidualOrdinaryFirstCoefficient s m lam) v := by
  intro Z'
  exact ordinaryInflation_separates_of_levi N Z' (quaternionicOrdinaryProjection_surjective s m)
    (quaternionicResidualOrdinaryFirstCoefficient s m lam)
    (fun w ↦ quaternionicOrdinaryFirstCoefficient_separates s m lam x w) v

end SectionFive
end ClassicalFPP
