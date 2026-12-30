import ClassicalFPP.SectionFourTrivialPrescribedIntermediateSeparation

noncomputable section

set_option quotPrecheck false

open LieAlgebra Representation Langlands.RealCoveringGroups CategoryTheory
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2200
set_option maxHeartbeats 1250000
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

section AmbientTransport

variable {A B g l E : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    [AddCommGroup E] [Module ℂ E]
    {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B l} [Q.Presentation]

def HasAmbientEvaluationShift (X Y : Representations P)
    (εX : X.V →ₗ[ℂ] E) (εY : Y.V →ₗ[ℂ] E) : Prop :=
  ∃ F : (pointRepresentation X.coaction).Equiv (pointRepresentation Y.coaction),
    ∀ z, εY (F z) = εX z

def HasAmbientEvaluationShift.witness {X Y : Representations P}
    {εX : X.V →ₗ[ℂ] E} {εY : Y.V →ₗ[ℂ] E}
    (h : HasAmbientEvaluationShift X Y εX εY) :
    {F : (pointRepresentation X.coaction).Equiv (pointRepresentation Y.coaction) //
      ∀ u : X.V, εY (F u) = εX u} :=
  ⟨Classical.choose h, Classical.choose_spec h⟩

private theorem hasAmbientEvaluationShift_of_colinear {X Y : Representations P}
    (εX : X.V →ₗ[ℂ] E) (εY : Y.V →ₗ[ℂ] E)
    (F : X.V →ₗ[ℂ] Y.V) (hF : Function.Bijective F)
    (hcoact : (F.rTensor A).comp X.coact = Y.coact.comp F)
    (heval : ∀ z, εY (F z) = εX z) :
    HasAmbientEvaluationShift X Y εX εY :=
  ⟨Representation.Equiv.mk (LinearEquiv.ofBijective F hF)
    (fun k ↦ LinearMap.ext fun u ↦ (atPoint_natural k.ofConv F hcoact u).symm), heval⟩

private theorem transportAmbientEvaluation_shift {X Y X' Y' : Representations P}
    (hX : X = X') (hY : Y = Y') (εX : X'.V →ₗ[ℂ] E) (εY : Y'.V →ₗ[ℂ] E)
    (shift : HasAmbientEvaluationShift X' Y' εX εY) :
    HasAmbientEvaluationShift X Y (transportAmbientEvaluation hX εX)
      (transportAmbientEvaluation hY εY) := by
  cases hX
  cases hY
  exact shift

private theorem transportAmbientEvaluation_bijective {X Y X' Y' : Representations P}
    (hX : X = X') (hY : Y = Y') (εX : X'.V →ₗ[ℂ] E) (εY : Y'.V →ₗ[ℂ] E)
    (h : letI := X'.coaction; letI := Y'.coaction
         ∃ f : TauCeti.Comodule.Hom ℂ A X'.V Y'.V, Function.Bijective f ∧
           ∀ u, εY (f u) = εX u) :
    HasAmbientEvaluationShift X Y (transportAmbientEvaluation hX εX)
      (transportAmbientEvaluation hY εY) := by
  letI := X'.coaction
  letI := Y'.coaction
  obtain ⟨f,hf,he⟩ := h
  exact transportAmbientEvaluation_shift hX hY εX εY
    (hasAmbientEvaluationShift_of_colinear (X := X') (Y := Y') εX εY
      f.toLinearMap hf f.map_coact he)

end AmbientTransport

variable {n m R j b : ℕ}
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "Ax" => Fin n ⊕ Fin n
local notation "C" => compactSymplecticCoordinateAlgebra n
local notation "P" => originalSymplecticCartanPair n
local notation:max "B" x:arg => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x
local notation:max "L" x:arg => lemma47SplitLeviPair x
local notation:max "q" x:arg => lemma47OriginalSplitParabolicLie n x
local notation:max "r" x:arg => lemma47SplitCompactComplexRestriction x
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ i, 0 < d i) (he : Function.Injective d) (S : Finset (Fin b))

local notation "x" => lemma47SplitAxis I e d
local notation "E" => S.map (plateauTrivialLineAxis e)
local notation "c" => trivialLineMovingGrading E

variable (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
      (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) v)
    (Z : Representations (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)))

local notation "slen" => (complementaryWallTimes x E).card

variable (bside : Bool)

local notation "idx" => prescribedIntermediateSide e d S bside
local notation "a" => prescribedComplementaryFlags e d S s idx
local notation "D" => prescribedFineCoefficient e d hd he S s href Z idx
local notation "part" => prescribedComplementaryFlags_associated e d S s href idx

local notation "φ" => prescribedIntermediateCompactRefinement e d S s href bside
local notation "sep" => lemma47WallCompactAlgebraicPointsSeparate a
local notation "lt" => prescribedIntermediateSide_refines e d S s href bside
local notation "N" => lemma47SplitWallNormalizedData a c (φ).val (φ).property sep lt
local notation "inc" => lemma47SplitWallParabolicInclusion a c
local notation "hL" => lemma47SplitWallLevi_preservesBracket c
local notation:max "χ" t:arg v:arg => lemma47AssociatedDeterminantParameters e a (plateauTrivialLineParameters S t v)
local notation:max "ξ" t:arg v:arg => (χ t v).pullbackAlong inc
  (lemma47SplitWallParabolicInclusion_tangent a c (φ).val (φ).property sep)
  (lemma47SplitWallParabolicInclusion_adjoint a c (φ).val (φ).property sep)
local notation:max "Std" t:arg v:arg => prescribedComplementaryStandardModule e d hd he S s href Z t v idx

local notation:max "T" t:arg v:arg => prescribedIntermediateLocalStandard e d hd he S s href Z bside t v

local notation:max "ambientEq" t:arg v:arg =>
  prescribedIntermediateAmbientStandard_eq e d hd he S s href Z bside t v
local notation:max "nativeStd" t:arg v:arg =>
  (((lemma47SplitNormalizedData a).parameterFunctor (χ t v) (P).preservesBracket).obj (D).inducing)

local notation:max "nativeEval" t:arg v:arg =>
  (lemma47SplitNormalizedData a).parameterEvaluation (P).preservesBracket (χ t v) (D).inducing

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation transportAmbientEvaluation
set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedIntermediateAmbientEvaluation lemma47AssociatedDeterminantParameters

theorem exists_prescribedIntermediateAmbientShift (t : J → ℂ) (v : ℂ) :
    HasAmbientEvaluationShift (Std t 0) (Std t v)
      (prescribedIntermediateAmbientEvaluation e d hd he S s href Z bside t 0)
      (prescribedIntermediateAmbientEvaluation e d hd he S s href Z bside t v) := by
  exact transportAmbientEvaluation_bijective (ambientEq t 0) (ambientEq t v)
    (nativeEval t 0) (nativeEval t v)
    (lemma47Split_exists_compactEquiv_of_parameters a
      (lemma47AssociatedDeterminantGrades e a) (D).inducing
      (plateauTrivialLineParameters S t 0) (plateauTrivialLineParameters S t v))

end ClassicalFPP.SectionFour
