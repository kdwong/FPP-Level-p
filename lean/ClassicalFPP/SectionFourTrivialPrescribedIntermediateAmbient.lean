import ClassicalFPP.SectionFourTrivialPrescribedIntermediateAmbientExistence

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

section AmbientShiftWitness

variable {A g D : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup D] [Module ℂ D] {P : GKCoordinates A g} [P.Presentation]

private def AmbientShiftEvaluation {X Y : Representations P}
    (evX : X.V →ₗ[ℂ] D) (evY : Y.V →ₗ[ℂ] D)
    (F : (pointRepresentation X.coaction).Equiv (pointRepresentation Y.coaction)) : Prop :=
  ∀ u : X.V, evY (F u) = evX u

private structure AmbientShiftWitness (X Y : Representations P)
    (evX : X.V →ₗ[ℂ] D) (evY : Y.V →ₗ[ℂ] D) where
  equiv : (pointRepresentation X.coaction).Equiv (pointRepresentation Y.coaction)
  evaluation : AmbientShiftEvaluation evX evY equiv

private def chooseAmbientShift (X Y : Representations P)
    (evX : X.V →ₗ[ℂ] D) (evY : Y.V →ₗ[ℂ] D)
    (h : HasAmbientEvaluationShift X Y evX evY) : AmbientShiftWitness X Y evX evY :=
  let chosen := HasAmbientEvaluationShift.witness h
  ⟨chosen.val, chosen.property⟩

end AmbientShiftWitness

variable {n m R j b : ℕ}
local notation "J" => Lemma47SplitBlock R j b

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ i, 0 < d i) (he : Function.Injective d) (S : Finset (Fin b))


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

variable (bside : Bool)

local notation:max "Std" t:arg v:arg => prescribedComplementaryStandardModule e d hd he S s href Z t v
  (prescribedIntermediateSide e d S bside)

local notation:max "ambientEv" t:arg v:arg =>
  prescribedIntermediateAmbientEvaluation e d hd he S s href Z bside t v

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private opaque prescribedIntermediateAmbientShiftWitness (t : J → ℂ) (v : ℂ) :
    AmbientShiftWitness (Std t 0) (Std t v) (ambientEv t 0) (ambientEv t v) :=
  chooseAmbientShift (Std t 0) (Std t v) (ambientEv t 0) (ambientEv t v)
    (exists_prescribedIntermediateAmbientShift e d hd he S s href Z bside t v)

abbrev prescribedIntermediateAmbientShift (t : J → ℂ) (v : ℂ) :
    (pointRepresentation (Std t 0).coaction).Equiv (pointRepresentation (Std t v).coaction) :=
  (prescribedIntermediateAmbientShiftWitness e d hd he S s href Z bside t v).equiv

theorem prescribedIntermediateAmbientShift_evaluation (t : J → ℂ) (v : ℂ) :
    AmbientShiftEvaluation (ambientEv t 0) (ambientEv t v)
      (prescribedIntermediateAmbientShift e d hd he S s href Z bside t v) :=
  (prescribedIntermediateAmbientShiftWitness e d hd he S s href Z bside t v).evaluation


end ClassicalFPP.SectionFour
