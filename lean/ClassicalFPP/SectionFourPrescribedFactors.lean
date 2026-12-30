import ClassicalFPP.SectionFourPrescribedLongImage
import ClassicalFPP.SectionFourTwistedInitialRestriction
import ClassicalFPP.NormalizedChainRescaling
import ClassicalFPP.SectionFourPrescribedChain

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


variable {r : ℕ}
local notation "Ax" => Fin (r + 1) ⊕ Fin (r + 1)
local notation "w" => splitDiagonalWeights (R := ℝ) («I» := Fin (r + 1))
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "res" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie (r + 1) a
local notation:max "par" a:arg => lemma47OriginalSplitParabolicLie (r + 1) a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P₀" => originalSymplecticCartanPair (r + 1)

local notation "A₀" => (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (r + 1))
local notation "E" => symplecticComplexification (I := Fin (r + 1))
local notation "P" => (originalSymplecticCartanPair (r + 1)).pairCoordinates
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


variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (r + 1))
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ i, 0 < d i) (he : Function.Injective d) (S : Finset (Fin b))
    (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
      (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin (r + 1) ⊕ Fin (r + 1),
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

local notation:max "idx" i:arg a:arg => (Option.some (complementaryFineIndex e d S i a))
local notation:max "V₁" i:arg a:arg v:arg =>
  (prescribedWallRelativeStandardModule e d hd he S s href Z i a t ((v : Ray).val : ℂ))
local notation:max "res₁" i:arg a:arg v:arg =>
  (prescribedWallRestrictionMap e d hd he S s href Z i a t ((v : Ray).val : ℂ)).toLinearMap
local notation:max "st₁" i:arg a:arg v:arg =>
  (prescribedAdjacentStage e d hd he S s href Z t i a ((v : Ray).val : ℂ))
local notation:max "op₁" v:arg i:arg => (K.family.operator v (some (Fin.castSucc i)) (some (Fin.succ i))
  (ord.adjacent K v i))

open AlgebraicKnappSteinFamily

set_option maxHeartbeats 1300000 in
/-- The product of the selected initial operator and the
individually normalized wall operators has the prescribed
Langlands quotient as its image. -/
theorem prescribed_factors_from_selected_projection
    (k : Fin R → ℕ) (δ : CompactType (compactSymplecticCoordinateAlgebra (r + 1)))
    (Q : Ray → Representations.{0} P)
    (hQ : ∀ v, (Q v).IsIrreducible) (hδ : ∀ v, δ.Occurs (Q v).coaction)
    (q : ∀ v, Y₀ v ⟶ Q v) (hq : ∀ v, Function.Surjective (Representations.linearMap (q v)))
    (p : U.inner.standard ⟶ U.inner.standard)
    (hp : ∀ v, r₀ p v ≫ q v = q v ∧ r₀ p v ≫ long₀ v ≠ 0 ∧
      (Representations.linearMap (r₀ p v ≫ long₀ v)).ker = (Representations.linearMap (q v)).ker)
    (hn : ∀ v i (T : V₁ i false v ⟶ V₁ i true v), T ≠ 0 →
      ∃ z : ℂ, z ≠ 0 ∧ PrescribedAdjacentLowestNormalization e d hd he S s href Z i t
        (v.val : ℂ) k (z • T)) :
    Nonempty (PrescribedTrivialLineKnappSteinData e d hd he S k t s href Z δ Q) := by
  let f := fun v ↦ r₀ p v
  let β := fun v ↦ f v ≫ first₀ v
  have h := fun v i ↦ ord.initial K v (some i)
  have ht' := fun v i ↦ ord.terminal K v (some i)
  have ha := ord.adjacent K
  have hne := K.family.adjacent_ne_zero f h ha ht' (fun v ↦ (hp v).2.1)
  have ha' (v : Ray) (i : Fin N) := prescribed_adjacent_relative_operator ord K v i (hne v i)
  have hz (v : Ray) (i : Fin N) := hn v i (ha' v i).choose (ha' v i).choose_spec.1
  let z := fun v i ↦ (hz v i).choose
  let α := fun v i ↦ z v i • op₁ v i
  let T := fun v i ↦ z v i • (ha' v i).choose
  have hk (v : Ray) := K.family.initialProduct_selected_kernel f h ha α
    (fun v i ↦ ⟨z v i, (hz v i).choose_spec.1, rfl⟩) v (hp v).2.1
  have hb := prescribed_twisted_initial ord K U p
  exact prescribedKnappStein_of_factors e d hd he S t s href Z β α k δ Q hQ hδ
    hb.choose hb.choose_spec T
    (fun v i ↦ (ha' v i).choose_spec.2.smul (z v i))
    (fun v i ↦ (hz v i).choose_spec.2) q hq
    (fun v ↦ (hk v).1) (fun v ↦ ((hk v).2.trans (hp v).2.2).ge)

set_option maxHeartbeats 900000 in
include ord in
/-- The quotient and the multiplicity-one occurrence select the
summand. No long-image assumption is needed. -/
theorem prescribed_family_from_relative_normalizations
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (hZ : DiscreteSplitFibre x (L x) (res x) LieHom.id Z)
    (k : Fin R → ℕ) (δ : CompactType (compactSymplecticCoordinateAlgebra (r + 1)))
    (Q : Ray → Representations.{0} P)
    (hQ : ∀ v, (Q v).IsIrreducible) (hδ : ∀ v, δ.Occurs (Q v).coaction)
    (hm : ∀ v, letI := δ.action; letI := (Y₀ v).coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A₀ (Fin δ.dim → ℂ) (Y₀ v).V) = 1)
    (q : ∀ v, Y₀ v ⟶ Q v) (hq : ∀ v, Function.Surjective (Representations.linearMap (q v)))
    (hn : ∀ v i (T : V₁ i false v ⟶ V₁ i true v), T ≠ 0 →
      ∃ z : ℂ, z ≠ 0 ∧ PrescribedAdjacentLowestNormalization e d hd he S s href Z i t
        (v.val : ℂ) k (z • T)) :
    Nonempty (PrescribedTrivialLineKnappSteinData e d hd he S k t s href Z δ Q) := by
  let K' := Classical.choice (prescribed_normalized_values (hIntegrals := hIntegrals) e d hd he S s href Z t ht hZ)
  let U' := Classical.choice (PrescribedRayOrder.zero_stage (hd := hd) (he := he)
    (s := s) (href := href) (Z := Z) (ht := ht) ord)
  have hp := prescribed_long_selected_projection (hSplitImage := hSplitImage) ord K' U' hZ δ hQ hδ hm q hq
  exact prescribed_factors_from_selected_projection ord K' U' k δ Q hQ hδ q hq
    hp.choose hp.choose_spec.2 hn

end ClassicalFPP.SectionFour
