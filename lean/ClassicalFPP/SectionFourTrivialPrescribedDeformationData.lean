import ClassicalFPP.SectionFourTrivialPrescribedIntermediateRestriction
import ClassicalFPP.SectionFourTrivialPrescribedIntermediateTwist
import ClassicalFPP.SectionFourTrivialIntermediateComparison

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups CategoryTheory Representation TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

set_option allowUnsafeReducibility true in
attribute [local irreducible] prescribedComplementaryStandardModule prescribedIntermediateLocalStandard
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

/-- Restriction of the first factor at every parameter to the common
determinant twist of one operator at the initial parameter. -/
def PrescribedIntermediateKnappStein (F : AlgebraicKnappSteinFamily Std)
    (h : ∀ v, F.regular v none (sidx 0)) : Prop :=
  ∃ M : L₀ ⟶ L₁, ∀ v : Ray,
    RestrictsToOperator (ambient false (v.val : ℂ)) (ambient true (v.val : ℂ))
      (relative false (v.val : ℂ)) (relative true (v.val : ℂ))
      (F.operator v none (sidx 0) (h v))
      (prescribedIntermediateTwistedOperator e d hd he S s href Z t M (v.val : ℂ))
      (res false (v.val : ℂ)).toLinearMap (res true (v.val : ℂ)).toLinearMap


/-- The regular operators and the specified irreducible quotients
for a family of algebraic standard modules. -/
structure TrivialLineDeformationData (a : ℕ)
    (Y : Ray → Option (Fin (a + 1)) → Representations.{0} (P).pairCoordinates)
    (first : ∀ F : AlgebraicKnappSteinFamily Y, (∀ v, F.regular v none (some 0)) → Prop)
    (δ : CompactType C) (Q : Ray → Representations.{0} (P).pairCoordinates) where
  family : AlgebraicKnappSteinFamily Y
  frontRegular : ∀ v, family.regular v none (some 0)
  longRegular : ∀ v, family.regular v none (some (Fin.last a))
  adjacentRegular : ∀ (v : Ray) (i j : Fin (a + 1)), i ≤ j →
    family.regular v (some i) (some j)
  intermediate : first family frontRegular
  quotient : ∀ v, Y v none ⟶ Q v
  quotientSurjective : ∀ v, Function.Surjective (Representations.linearMap (quotient v))
  longImage : ∀ v, let A₀ := family.operator v none (some (Fin.last a)) (longRegular v)
    (Representations.intertwinerImage A₀).IsIrreducible ∧
    δ.Occurs (Representations.intertwinerImage A₀).coaction

/-- The prescribed quotient and its normalized family. The first
operator restricts to a common determinant twist. -/
abbrev PrescribedTrivialLineDeformationData (δ : CompactType C)
    (Q : Ray → Representations.{0} (P).pairCoordinates) :=
  TrivialLineDeformationData (r := r) N Std
    (PrescribedIntermediateKnappStein e d hd he S t s href Z) δ Q

end

end ClassicalFPP.SectionFour
