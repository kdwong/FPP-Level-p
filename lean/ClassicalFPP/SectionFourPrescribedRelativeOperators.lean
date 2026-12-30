import ClassicalFPP.SectionFourIntermediateOperatorLift
import ClassicalFPP.SectionFourPrescribedChain
import ClassicalFPP.SectionFourPrescribedOperatorLifts

/-! The rank-one and intermediate comparison identities in Proposition 4.10
are consequences of induction in stages. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups CategoryTheory Representation TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option cleanup.letToHave false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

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



set_option allowUnsafeReducibility true in
attribute [local irreducible] prescribedIntermediateLocalStandard
  prescribedIntermediateRestriction prescribedIntermediateTwistedOperator

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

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

local notation "x" => lemma47SplitAxis I e d
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) («I» := Fin (r + 1))
local notation "MovingAxes" => S.map (plateauTrivialLineAxis e)
local notation "N" => (complementaryWallTimes x MovingAxes).card
local notation "sidx" j => (Option.some (α := Fin (N + 1)) j)
local notation "τweight" τ => originalNativeCompactWeight rank (fun i ↦ (τ i : ℂ))
local notation "SympConj" => originalSymplecticPairConjugation rank

section

variable (t : Lemma47SplitBlock R l b → ℂ)
    (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R l b) e d)
      (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin (r + 1) ⊕ Fin (r + 1),
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R l b) e d) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R l b) e d) v)
    (Z : Representations.{0} (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R l b) e d)))

local notation "Std" => (fun v : Ray ↦
  prescribedComplementaryStandardModule e d hd he S s href Z t (v.val : ℂ))
local notation "L₀" => prescribedIntermediateLocalStandard e d hd he S s href Z false t 0
local notation "L₁" => prescribedIntermediateLocalStandard e d hd he S s href Z true t 0

local notation:max "ambient" side:arg z:arg =>
  prescribedComplementaryStandardModule e d hd he S s href Z t z (prescribedIntermediateSide e d S side)
local notation:max "relative" side:arg z:arg =>
  prescribedIntermediateLocalStandard e d hd he S s href Z side t z
local notation:max "res" side:arg z:arg =>
  prescribedIntermediateRestriction e d hd he S s href Z side t z

open AlgebraicKnappSteinFamily
set_option maxHeartbeats 1400000
set_option maxRecDepth 2400

local notation:max "Wall" i:arg side:arg v:arg =>
  prescribedWallRelativeStandardModule e d hd he S s href Z i side t ((v : Ray).val : ℂ)
local notation:max "R₀" i:arg side:arg v:arg =>
  (prescribedWallRestrictionMap e d hd he S s href Z i side t ((v : Ray).val : ℂ)).toLinearMap

local notation "c₀" => (trivialLineMovingGrading MovingAxes)
local notation:max "P₀" side:arg v:arg => ambient side ((v : Ray).val : ℂ)
local notation:max "D₀" side:arg v:arg => relative side ((v : Ray).val : ℂ)
local notation:max "S₀" side:arg v:arg => (res side ((v : Ray).val : ℂ)).toLinearMap

/-- Induce the same operator on the intermediate Levi after the common
determinant twist at every parameter. -/
theorem exists_prescribedFrontFactor (M : L₀ ⟶ L₁) (v : Ray) :
    ∃ b : Std v none ⟶ Std v (sidx 0),
      RestrictsToOperator (P₀ false v) (P₀ true v) (D₀ false v) (D₀ true v) b
        (prescribedIntermediateTwistedOperator e d hd he S s href Z t M (v.val : ℂ))
        (S₀ false v) (S₀ true v) :=
  induced_operator_restricts (lemma47SplitNormalizedData c₀) (P).preservesBracket
    (zeroPrincipalStageParameter c₀ (fun _ ↦ 0))
    (X := P₀ false v) (Y := P₀ true v) (U := D₀ false v) (V := D₀ true v)
    (S₀ false v) (S₀ true v)
    (prescribedIntermediateRestriction_isStage e d hd he S s href Z false t (v.val : ℂ))
    (prescribedIntermediateRestriction_isStage e d hd he S s href Z true t (v.val : ℂ))
    (prescribedIntermediateTwistedOperator e d hd he S s href Z t M (v.val : ℂ))

/-- Induce a single relative intertwiner across the chosen wall. -/
theorem exists_prescribedWallFactor (v : Ray) (i : Fin N) (T : Wall i false v ⟶ Wall i true v) :
    ∃ a : Std v (sidx (complementaryFineIndex e d S i false)) ⟶ Std v (sidx (complementaryFineIndex e d S i true)),
      RestrictsToOperator (Std v (sidx (complementaryFineIndex e d S i false))) (Std v (sidx (complementaryFineIndex e d S i true)))
        (Wall i false v) (Wall i true v) a T (R₀ i false v) (R₀ i true v) :=
  induced_operator_restricts (lemma47SplitNormalizedData (s.descendingWall i)) (P).preservesBracket
    (zeroPrincipalStageParameter (s.descendingWall i) (fun _ ↦ 0))
    (X := Std v (sidx (complementaryFineIndex e d S i false))) (Y := Std v (sidx (complementaryFineIndex e d S i true)))
    (U := Wall i false v) (V := Wall i true v) (R₀ i false v) (R₀ i true v)
    (prescribedWallRestriction_isStage e d hd he S s href Z i false t (v.val : ℂ))
    (prescribedWallRestriction_isStage e d hd he S s href Z i true t (v.val : ℂ)) T

local notation:max "front" M:arg => (fun v ↦ Classical.choose
  (exists_prescribedFrontFactor e d hd he S t s href Z M v))
local notation:max "adjacent" T:arg => (fun v i ↦ Classical.choose
  (exists_prescribedWallFactor e d hd he S t s href Z v i (T v i)))

/-- The actual ambient long product formed from relative intertwiners. -/
def prescribedInducedProduct (M : L₀ ⟶ L₁)
    (T : ∀ v : Ray, ∀ i : Fin N, Wall i false v ⟶ Wall i true v) (v : Ray) :
    Std v none ⟶ Std v (sidx (Fin.last N)) :=
  initialProduct Std (front M) (adjacent T) v (Fin.last N)

/-- A sufficient criterion for the prescribed datum of Proposition 4.10.
Only the relative operators, their lowest normalizations, the prescribed
quotient maps, nonvanishing and a kernel inclusion enter as hypotheses. -/
theorem prescribedKnappStein_of_relative_operators
    (k : Fin R → ℕ) (δ : CompactType C) (Q : Ray → Representations.{0} (P).pairCoordinates)
    (hQ : ∀ v, (Q v).IsIrreducible) (hδ : ∀ v, δ.Occurs (Q v).coaction)
    (M : L₀ ⟶ L₁) (T : ∀ v : Ray, ∀ i : Fin N, Wall i false v ⟶ Wall i true v)
    (hn : ∀ (v : Ray) (i : Fin N),
      PrescribedAdjacentLowestNormalization e d hd he S s href Z i t (v.val : ℂ) k (T v i))
    (q : ∀ v, Std v none ⟶ Q v) (hq : ∀ v, Function.Surjective (Representations.linearMap (q v)))
    (hne : ∀ v, prescribedInducedProduct e d hd he S t s href Z M T v ≠ 0)
    (hk : ∀ v, (Representations.linearMap (q v)).ker ≤
      (Representations.linearMap (prescribedInducedProduct e d hd he S t s href Z M T v)).ker) :
    Nonempty (PrescribedTrivialLineKnappSteinData e d hd he S k t s href Z δ Q) :=
  prescribedKnappStein_of_factors e d hd he S t s href Z (front M) (adjacent T)
    k δ Q hQ hδ M (fun v ↦ Classical.choose_spec (exists_prescribedFrontFactor e d hd he S t s href Z M v))
    T (fun v i ↦ Classical.choose_spec (exists_prescribedWallFactor e d hd he S t s href Z v i (T v i)))
    hn q hq hne hk

end

end ClassicalFPP.SectionFour
