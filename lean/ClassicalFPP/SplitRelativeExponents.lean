import ClassicalFPP.SectionFourRelativeFlagStages
import ClassicalFPP.SectionFourPrescribedRegularity

/-! The common relative character and strict positivity at an opposite pair. -/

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


/-- The trace character of the inner parabolic, in fixed signed
coordinates. The compact part is already in the definition of a
relative stage. -/
structure SplitStage.HasExponent {d y : Fin n → ℝ} {D : SplitFibre d}
    (M : SplitStage D y) (u : Fin n → ℝ) : Prop where
  central : ∀ i j, w d i = w d j → w u i = w u j
  differential : ∀ X, M.twist.differential X =
    ∑ i : Fin n, (u i : ℂ) * ((E) X.val.val).val (.inl i) (.inl i)

/-- The two relative parabolics are opposite. The common
determinant character is strictly positive on their crossed roots. -/
structure StrictRelativeOpposition (d d' y u : Fin n → ℝ) : Prop where
  reversed : ∀ i j, w y i = w y j → w d i < w d j → w d' j < w d' i
  positive : ∀ i j, w y i = w y j → w d i < w d j → 0 < realSplitCorootValue u i j

section

variable (y c : Fin n → ℝ)
    (f : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c) →ₐc[ℂ] (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y))
    (hf : f.comp (lemma47SplitCompactComplexRestriction c) = lemma47SplitCompactComplexRestriction y)
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y))
    (h : ∀ i j : Fin n ⊕ Fin n, OrdinaryInduction.splitDiagonalWeights (R := ℝ) c i <
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) c j → OrdinaryInduction.splitDiagonalWeights (R := ℝ) y i <
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) y j)

include hf h in
theorem splitRelativeWallStage_exponent
    (Z : Representations.{0} (L y)) (χ : PairCharacter (lemma47SplitParabolicPair y))
    (hχ : (χ.value : B y) = 1) (u : Fin n → ℝ)
    (hν : SplitExponent (D := fullLeviFibre y Z) (lemma47SplitNormalizedData y) χ u) :
    (splitRelativeWallStage y c f hf hB h Z χ hχ).HasExponent u :=
  ⟨hν.central, fun X ↦ hν.differential (lemma47SplitWallParabolicInclusion y c X)⟩

end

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
local notation:max "idx" i:arg a:arg => (Option.some (complementaryFineIndex e d S i a))

include hd he ht in
/-- The determinant character on each side is the restriction
of the very same signed exponent in the fixed frame. -/
theorem prescribed_adjacent_exponent (v : Ray) (i : Fin N) (a : Bool) :
    (prescribedAdjacentStage e d hd he S s href Z t i a (v.val : ℂ)).HasExponent (u v) :=
  splitRelativeWallStage_exponent (g (idx i a)) (s.descendingWall i)
    (prescribedWallCompactRefinement e d S s i a).val
    (prescribedWallCompactRefinement e d S s i a).property
    (prescribedWallFinePointsSeparate e d hd he S s href Z i a)
    (prescribedWallGrade_lt e d S s i a) (Cf (idx i a)).inducing
    (lemma47AssociatedDeterminantParameters e (g (idx i a))
      (plateauTrivialLineParameters S t (v.val : ℂ))) rfl (u v)
    (prescribed_split_exponent e d hd he S s href Z t ht v (idx i a))

variable {e d S t}

theorem PrescribedRayOrder.positive_opposition (ord : PrescribedRayOrder e d S t)
    (v : Ray) (i : Fin N) :
    StrictRelativeOpposition (g (idx i false)) (g (idx i true)) (s.descendingWall i) (u v) := by
  have rev (a b : Ax) (heq : w (s.descendingWall i) a = w (s.descendingWall i) b)
      (hab : w (g (idx i false)) a < w (g (idx i false)) b) :
      w (g (idx i true)) b < w (g (idx i true)) a :=
    ((s.descending_comparison_reversed_iff i a b).mpr ⟨hab, heq⟩).2
  exact ⟨rev, fun a b heq hab ↦ realSplitCorootValue_pos
    (sub_pos.mpr (ord.strict s v i a b hab (rev a b heq hab)))⟩

end ClassicalFPP.SectionFour
