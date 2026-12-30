import ClassicalFPP.SectionFourPrescribedZeroStage
import ClassicalFPP.SplitKnappSteinLongImage
import ClassicalFPP.SplitSelectedProjector
import ClassicalFPP.StageRestrictionCovariance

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

/-- The positive image is taken after restriction to one
irreducible summand of the zero-parameter induction. -/
theorem prescribed_long_on_summand
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (hZ : DiscreteSplitFibre x (L x) (res x) LieHom.id Z)
    (v : Ray) {k : ℕ} {V : Fin k → Representations.{0} (L c₀)} (b' : Bicone V)
    (hi : ∀ i, (V i).IsIrreducible) (j' : U.inner.standard ≅ b'.pt) (i : Fin k) :
    let G := (N₀).parameterFunctor (χ₀ v) (P₀).preservesBracket
    SectionThree.PositiveLanglandsImage (originalNativeCompactWeightData n)
      (G.map (b'.ι i ≫ j'.inv) ≫ (U.iso v).inv ≫ long₀ v) :=
  SplitFlagSeries.NormalizedValues.long_image (hSplitImage := hSplitImage) D₀ K
    (v := v) (a := none) (t := lastFlag) hZ (ord.initial K v lastFlag)
    (prescribed_flag_opposition e d S s) U.inner U.zero (ord.constant v)
    (U.weight v) (U.odd v) (U.axis v) (U.iso v) (U.evaluation v) b' hi j' i

/-- Multiplicity one selects the same summand at every point.
The comparison with the irreducible quotient is an equality of
kernels in the original standard module. -/
theorem prescribed_long_selected_projection
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (hZ : DiscreteSplitFibre x (L x) (res x) LieHom.id Z)
    {Q : Ray → Representations.{0} P}
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hQ : ∀ v, (Q v).IsIrreducible) (hδ : ∀ v, δ.Occurs (Q v).coaction)
    (hm : ∀ v, letI := δ.action; letI := (Y₀ v).coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A₀ (Fin δ.dim → ℂ) (Y₀ v).V) = 1)
    (q : ∀ v, Y₀ v ⟶ Q v) (hq : ∀ v, Function.Surjective (Representations.linearMap (q v))) :
    ∃ p : U.inner.standard ⟶ U.inner.standard, p ≫ p = p ∧
      ∀ v, r₀ p v ≫ q v = q v ∧ r₀ p v ≫ long₀ v ≠ 0 ∧
        (Representations.linearMap (r₀ p v ≫ long₀ v)).ker = (Representations.linearMap (q v)).ker := by
  have hT := RelativeSplitInduction.decomposition (splitStage_levi_preservesBracket c₀)
    (U.inner.relative.at_zero hZ U.zero)
  exact split_selected_projection o c₀ U.inner.standard hT
    (fun v ↦ χ₀ v) (fun _ ↦ rfl)
    (X := Y₀) (Q := Q) (W := fun v ↦ (D₀).standard v lastFlag)
    δ hQ hδ hm q hq (fun v ↦ long₀ v) U.iso
    (fun v {_} {_} b' hi j' i ↦ prescribed_long_on_summand (hSplitImage := hSplitImage) ord K U hZ v b' hi j' i)

end ClassicalFPP.SectionFour
