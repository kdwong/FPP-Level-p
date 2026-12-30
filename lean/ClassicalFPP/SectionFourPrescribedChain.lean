import ClassicalFPP.SectionFourTrivialPrescribedKnappSteinData
import ClassicalFPP.AlgebraicKnappSteinChain
import ClassicalFPP.SectionFourDeformationByFactors

/-! Construction of the forward family in Proposition 4.10 along one
prescribed sequence of changes of parabolic. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups CategoryTheory Representation TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option cleanup.letToHave false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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

private theorem restricts_of_eq
    {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B l} [Q.Presentation]
    {X Y : Representations.{0} P} {U V : Representations.{0} Q}
    {a a' : X ⟶ Y} {m : U ⟶ V} {r : X.V →ₗ[ℂ] U.V} {s : Y.V →ₗ[ℂ] V.V}
    (h : a = a') (h' : RestrictsToOperator X Y U V a' m r s) :
    RestrictsToOperator X Y U V a m r s := h.symm ▸ h'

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

/-- On a fixed ordered sequence it suffices to construct the initial
operator and the adjacent operators. All nonadjacent comparisons and the
regular cocycle are consequences of their ordered products. -/
theorem prescribedKnappStein_of_factors
    (B : ∀ v, Std v none ⟶ Std v (sidx 0))
    (A : ∀ v, ∀ i : Fin N, Std v (sidx i.castSucc) ⟶ Std v (sidx i.succ))
    (k : Fin R → ℕ) (δ : CompactType C) (Q : Ray → Representations.{0} (P).pairCoordinates)
    (hQ : ∀ v, (Q v).IsIrreducible) (hδ : ∀ v, δ.Occurs (Q v).coaction)
    (M : L₀ ⟶ L₁)
    (hM : ∀ v : Ray,
      RestrictsToOperator (ambient false (v.val : ℂ)) (ambient true (v.val : ℂ))
        (relative false (v.val : ℂ)) (relative true (v.val : ℂ))
        (B v) (prescribedIntermediateTwistedOperator e d hd he S s href Z t M (v.val : ℂ))
        (res false (v.val : ℂ)).toLinearMap (res true (v.val : ℂ)).toLinearMap)
    (T : ∀ v : Ray, ∀ i : Fin N, Wall i false v ⟶ Wall i true v)
    (hT : ∀ (v : Ray) (i : Fin N), RestrictsToOperator
      (Std v (sidx (complementaryFineIndex e d S i false)))
      (Std v (sidx (complementaryFineIndex e d S i true)))
      (Wall i false v) (Wall i true v) (A v i) (T v i) (R₀ i false v) (R₀ i true v))
    (hn : ∀ (v : Ray) (i : Fin N), PrescribedAdjacentLowestNormalization (r := r) (m := m) (R := R) (l := l) (b := b) e d hd he S s href Z i t (v.val : ℂ) k (T v i))
    (q : ∀ v, Std v none ⟶ Q v) (hq : ∀ v, Function.Surjective (Representations.linearMap (q v)))
    (hne : ∀ v, initialProduct Std B A v (Fin.last N) ≠ 0)
    (hk : ∀ v, (Representations.linearMap (q v)).ker ≤
      (Representations.linearMap (initialProduct Std B A v (Fin.last N))).ker) :
    Nonempty (PrescribedTrivialLineKnappSteinData e d hd he S k t s href Z δ Q) := by
  have hfirst : PrescribedIntermediateKnappStein e d hd he S t s href Z
      (ofChain Std B A) (fun _ ↦ trivial) :=
    ⟨M, fun v ↦ restricts_of_eq (ofChain_first Std B A v) (hM v)⟩
  have hadj : PrescribedAdjacentKnappStein e d hd he S k t s href Z
      (ofChain Std B A) (fun _ _ _ h ↦ h) :=
    fun v i ↦ ⟨T v i, restricts_of_eq (ofChain_adjacent Std B A v i) (hT v i), hn v i⟩
  exact ⟨⟨trivialLineDeformation_of_factors (r := r) Std B A
    (PrescribedIntermediateKnappStein e d hd he S t s href Z) hfirst δ Q hQ hδ q hq hne hk,
    hadj⟩⟩

end

end ClassicalFPP.SectionFour
