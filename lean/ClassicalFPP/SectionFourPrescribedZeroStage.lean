import ClassicalFPP.SectionFourTrivialWallPointSeparation
import ClassicalFPP.SectionFourPrescribedRegularity
import ClassicalFPP.SplitExponentStages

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

/-- The induction at relative parameter zero and the ordinary
induction isomorphisms with its twists. The last condition fixes
the isomorphism on all compact vectors. -/
structure PrescribedZeroStage where
  inner : SplitStage W₀ c₀
  zero : ∀ X, inner.twist.differential X = 0
  weight : Set.Ici (0 : ℝ) → ℝ → ℂ
  odd : ∀ v a, weight v (-a) = -weight v a
  axis : ∀ v i, weight v (c₀ i) = (u v i : ℂ)
  iso : ∀ v, Y₀ v ≅ ((N₀).parameterFunctor
    (zeroPrincipalStageParameter c₀ (weight v)) (P₀).preservesBracket).obj inner.standard
  evaluation : ∀ v, EvaluatesInStages inner (ε₀ v)
    N₀ (zeroPrincipalStageParameter c₀ (weight v)) (iso v)

variable {e d hd he S s href Z t ht}
    (ord : PrescribedRayOrder e d S t)

include ord in
theorem PrescribedRayOrder.weight (v : Ray) :
    ∃ ψ : ℝ → ℂ, (∀ z, ψ (-z) = -ψ z) ∧ ∀ i, ψ (c₀ i) = (u v i : ℂ) := by
  refine exists_odd_split_character c₀ (u v) ?_
  intro i j hij
  exact le_antisymm
    (le_of_not_gt fun h ↦ hij.le.not_gt ((ord.constant v j i).mpr h))
    (le_of_not_gt fun h ↦ hij.ge.not_gt ((ord.constant v i j).mpr h))

include ord in
/-- A single coarser parabolic suffices, including at the initial
point. Its signed blocks are the level sets of the initial exponent. -/
theorem PrescribedRayOrder.zero_stage :
    Nonempty (PrescribedZeroStage e d hd he S s href Z t ht) := by
  have h := exists_splitStageCompactRestriction x c₀ ord.refines
  let f := h.choose
  let sep := lemma47WallCompactAlgebraicPointsSeparate x
  let ψ := fun v ↦ (ord.weight v).choose
  have hs (v : Ray) := splitStage_iso_of_outer_exponent x c₀ f h.choose_spec sep ord.refines
    Z (u v) ((D₀).character v none) ((D₀).exponent v none) (ψ v)
    (ord.weight v).choose_spec.1 (ord.weight v).choose_spec.2
  exact ⟨⟨splitDeterminantStage x c₀ f h.choose_spec sep ord.refines Z (fun _ ↦ 0),
    splitDeterminantStage_zero x c₀ f h.choose_spec sep ord.refines Z, ψ,
    fun v ↦ (ord.weight v).choose_spec.1, fun v ↦ (ord.weight v).choose_spec.2,
    fun v ↦ (hs v).choose, fun v ↦ (hs v).choose_spec⟩⟩

end ClassicalFPP.SectionFour
