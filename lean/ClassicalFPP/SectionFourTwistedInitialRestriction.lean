import ClassicalFPP.SectionFourTrivialPrescribedIntermediateSourceNaturality
import ClassicalFPP.ShiftedRelativeSelection
import ClassicalFPP.SectionFourMovingProjection
import ClassicalFPP.SectionFourTrivialPrescribedIntermediateTwist

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 400000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour
open OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


variable {n : ℕ}
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => splitDiagonalWeights (R := ℝ) («I» := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "res" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie n a
local notation:max "par" a:arg => lemma47OriginalSplitParabolicLie n a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P₀" => originalSymplecticCartanPair n

local notation "A₀" => (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)
local notation "E" => symplecticComplexification (I := Fin n)
local notation "P" => (originalSymplecticCartanPair n).pairCoordinates
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation


variable {m R j b : ℕ}
local notation "J" => Lemma47SplitBlock R j b
local notation "I" => (@lemma47SplitBlockAxes R j b)
local notation "axes" e:max S:max => (Finset.map (plateauTrivialLineAxis e) S)
local notation "slopes" e:max S:max => (trivialLineMovingGrading (axes e S))
local notation "orig" e:max d:max => (lemma47SplitAxis I e d)
local notation "Refines" e:max d:max S:max => (∀ a c : Ax,
  w (slopes e S) a < w (slopes e S) c → w (orig e d) a < w (orig e d) c)


variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ i, 0 < d i) (he : Function.Injective d) (S : Finset (Fin b))
    (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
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
    (Z : Representations.{0} (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)))
    (t : Lemma47SplitBlock R j b → ℂ) (ht : ∀ i, conj (t i) = t i)

local notation "x" => (orig e d)
local notation "N" => (complementaryWallTimes x (axes e S)).card
local notation "Flag" => Option (Fin (N + 1))
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, le_refl (0 : ℝ)⟩ : Ray)
local notation "g" => prescribedComplementaryFlags e d S s
local notation "Cf" => prescribedFineCoefficient e d hd he S s href Z
local notation "part" => prescribedComplementaryFlags_associated e d S s href
local notation "Std" => prescribedComplementaryStandardModule e d hd he S s href Z t
local notation "ev" => prescribedComplementaryNativeEvaluation e d hd he S s href Z t

local notation "u" => prescribedSplitExponent e S t
local notation "c₀" => orig e (fun i ↦ (t i).re)
local notation "z₀" => slopes e S
local notation "lastFlag" => (some (Fin.last N) : Flag)
local notation "fstFlag" => (some 0 : Flag)
local notation "D₀" => prescribedSplitSeries e d hd he S s href Z t ht
local notation "Y₀" => (fun v : Ray ↦ (D₀).standard v none)
local notation "ε₀" => (fun v : Ray ↦ (D₀).evaluation v none)
local notation "N₀" => lemma47SplitNormalizedData c₀
local notation "W₀" => (fullLeviFibre x Z)
variable {e d hd he S s href Z t ht}
    (ord : PrescribedRayOrder e d S t)
    (K : (prescribedSplitSeries e d hd he S s href Z t ht).NormalizedValues)

local notation "reg" => K.family.regular

variable (U : PrescribedZeroStage e d hd he S s href Z t ht)
local notation "χ₀" v:max => (zeroPrincipalStageParameter c₀ (U.weight v))
local notation "r₀" p:max v:max => (inducedThroughStage N₀ (P₀).preservesBracket (χ₀ v) (U.iso v) p)
local notation "long₀" v:max => (K.family.operator v none lastFlag (ord.initial K v lastFlag))

local notation:max "side₀" a:max => prescribedIntermediateSide e d S a
local notation:max "shift₀" a:max v:max => (prescribedIntermediateAmbientShift e d hd he S s href Z a t v)
local notation:max "first₀" v:max => (K.family.operator v none fstFlag (ord.initial K v fstFlag))
local notation:max "A₁" a:max v:max => (prescribedIntermediateAmbientEvaluation e d hd he S s href Z a t v)
local notation:max "L₁" a:max v:max => (prescribedIntermediateLocalStandard e d hd he S s href Z a t v)
local notation:max "R₁" a:max v:max => (prescribedIntermediateRestriction e d hd he S s href Z a t v)
local notation:max "E₁" a:max v:max => (prescribedIntermediateLocalShift e d hd he S s href Z a t v)
local notation:max "F₁" a:max v:max => (prescribedIntermediateLocalEvaluation e d hd he S s href Z a t v)
local notation:max "M₁" a:max v:max => (prescribedInitialStage e d hd he S s href Z t a v)

local notation:max "B₁" p:arg v:arg => (r₀ p v ≫ first₀ v)

/-- Project in the zero Levi, and restrict the first operator at
the initial point. Along the entire closed ray the new relative
operator is the determinant twist of this fixed map. -/
theorem prescribed_twisted_initial (p : U.inner.standard ⟶ U.inner.standard) :
    ∃ M : L₁ false 0 ⟶ L₁ true 0, ∀ v : Ray,
      RestrictsToOperator (Y₀ v) ((D₀).standard v fstFlag)
        (L₁ false (v.val : ℂ)) (L₁ true (v.val : ℂ)) (B₁ p v)
        (prescribedIntermediateTwistedOperator e d hd he S s href Z t M (v.val : ℂ))
        (R₁ false (v.val : ℂ)).toLinearMap (R₁ true (v.val : ℂ)).toLinearMap := by
  have hb := prescribed_projector_descends ord U p
  have hm := prescribed_initial_relative_operator ord K
  let M := hb.choose ≫ hm.choose
  refine ⟨M, fun v ↦ ?_⟩
  let z : ℂ := v.val
  exact selected_relative_shift (Y₀ o) ((D₀).standard o fstFlag) (Y₀ v) ((D₀).standard v fstFlag)
    (L₁ false 0) (L₁ true 0) (L₁ false z) (L₁ true z)
    (r₀ p o) (r₀ p v) hb.choose (first₀ o) (first₀ v) hm.choose
    (prescribedIntermediateTwistedOperator e d hd he S s href Z t M z)
    (R₁ false 0).toLinearMap (R₁ true 0).toLinearMap
    (R₁ false z).toLinearMap (R₁ true z).toLinearMap
    (shift₀ false z) (shift₀ true z) (E₁ false z) (E₁ true z)
    (prescribed_projector_shift U p v) (prescribed_first_shift ord K v)
    (fun y ↦ prescribedIntermediateShift_restriction e d hd he S s href Z false t z y)
    (fun y ↦ prescribedIntermediateShift_restriction e d hd he S s href Z true t z y)
    hb.choose_spec hm.choose_spec
    (prescribedIntermediateTwistedOperator_apply_shift e d hd he S s href Z t M z)

end ClassicalFPP.SectionFour
