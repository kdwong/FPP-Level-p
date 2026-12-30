import ClassicalFPP.SectionFourTrivialIntermediateComparison
import ClassicalFPP.SectionFourTrivialAdjacentLowestNormalization

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups CategoryTheory Representation TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000
set_option maxRecDepth 3200

namespace ClassicalFPP.SectionFour

open private prescribedComplementaryNativeStage from
  ClassicalFPP.SectionFourTrivialPrescribedStageModules

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedComplementaryNativeStage
  prescribedComplementaryStandardModule prescribedComplementaryNativeEvaluation

open private prescribedWallEvaluatedStandard from
  ClassicalFPP.SectionFourTrivialPrescribedWallModules

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedWallEvaluatedStandard evaluatedNormalizedInduction
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedWallRelativeStandardModule prescribedWallRelativeEvaluation prescribedWallRestrictionMap



private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

private def HasNormalizedRestriction
    {B C g l : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates B g} [P.Presentation] {Q : GKCoordinates C l} [Q.Presentation]
    (X Y : Representations.{0} P) (U V : Representations.{0} Q)
    (A : X ⟶ Y) (R : X.V →ₗ[ℂ] U.V) (S : Y.V →ₗ[ℂ] V.V) (N : (U ⟶ V) → Prop) : Prop :=
  ∃ T : U ⟶ V, RestrictsToOperator X Y U V A T R S ∧ N T

variable {n p r m R l b : ℕ}

local notation "rank" => r + 1
local notation "I" => @lemma47SplitBlockAxes R l b
local notation "J" => Lemma47SplitBlock R l b
local notation "C" => compactSymplecticCoordinateAlgebra rank
local notation "Cℂ" => ℂ ⊗[ℝ] C
local notation "P" => originalSymplecticCartanPair rank
local notation "K" => WithConv (C →ₐ[ℝ] ℝ)
local notation "κ" => complexPointHom C
local notation "ρ" c => ((pointRepresentation c).comp κ)
local notation "g₀" => LieAlgebra.Symplectic.sp (Fin rank) ℝ
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R l b) ≃ Fin (r + 1))
    (d : Lemma47SplitBlock R l b → ℝ)
    (hd : ∀ i, 0 < d i) (he : Function.Injective d) (S : Finset (Fin b))

local notation "x" => @lemma47SplitAxis rank (Fin m) J I e d
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) («I» := Fin (r + 1))
local notation "MovingAxes" => S.map (plateauTrivialLineAxis e)
local notation "N" => (complementaryWallTimes x MovingAxes).card
local notation "sidx" j => (Option.some (α := Fin (N + 1)) j)
local notation "τweight" τ => originalNativeCompactWeight rank (fun i ↦ (τ i : ℂ))
local notation "SympConj" => originalSymplecticPairConjugation rank

/-- The rank-one restriction identity and the three lowest compact
normalizations for the actual adjacent operators. -/
def PrescribedAdjacentKnappStein
    (k : Fin R → ℕ) (t : J → ℂ)
    (s : ComplementaryWallSequence
      (lemma47SplitAxis (@lemma47SplitBlockAxes R l b) e d) (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u z : Fin (r + 1) ⊕ Fin (r + 1),
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) z →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R l b) e d) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R l b) e d) z)
    (Z : Representations.{0} (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R l b) e d)))
    (F : AlgebraicKnappSteinFamily
      (fun v : Ray ↦ prescribedComplementaryStandardModule e d hd he S s href Z t (v.val : ℂ)))
    (hreg : ∀ (v : Ray) (i j : Fin (N + 1)), i ≤ j → F.regular v (sidx i) (sidx j)) : Prop :=
  ∀ (v : Ray) (i : Fin N),
    HasNormalizedRestriction
      (prescribedComplementaryStandardModule e d hd he S s href Z t (v.val : ℂ)
        (sidx (complementaryFineIndex e d S i false)))
      (prescribedComplementaryStandardModule e d hd he S s href Z t (v.val : ℂ)
        (sidx (complementaryFineIndex e d S i true)))
      (prescribedWallRelativeStandardModule e d hd he S s href Z i false t (v.val : ℂ))
      (prescribedWallRelativeStandardModule e d hd he S s href Z i true t (v.val : ℂ))
      (F.operator v (sidx i.castSucc) (sidx i.succ) (hreg v _ _ (Nat.le_succ i.val)))
      (prescribedWallRestrictionMap e d hd he S s href Z i false t (v.val : ℂ)).toLinearMap
      (prescribedWallRestrictionMap e d hd he S s href Z i true t (v.val : ℂ)).toLinearMap
      (PrescribedAdjacentLowestNormalization (r := r) (m := m) (R := R) (l := l) (b := b)
        e d hd he S s href Z i t (v.val : ℂ) k)

end ClassicalFPP.SectionFour
