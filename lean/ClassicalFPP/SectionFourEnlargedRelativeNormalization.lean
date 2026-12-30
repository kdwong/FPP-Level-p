import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SplitLowestScalar
import ClassicalFPP.SectionFourActiveLowestNormalization

noncomputable section
open Langlands.HarishChandra

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types false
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
    (t : Lemma47SplitBlock R j b → ℂ) (ht : ∀ i, conj (t i) = t i)
    (k : Fin R → ℕ) (hk : ∀ i, 0 < k i) (hk₂ : ∀ i, 2 ≤ k i)
    (H : HC.{0} (splitSymplecticPresentation m).pair) (hH : (ABPTV.inCoordinates (splitSymplecticPresentation m) H).IsIrreducible)
    (hHpos : ABPTV.IsUnitarizable (splitSymplecticPresentation m) H)
    (uH : H.obj.V) (huH : uH ≠ 0)
    (hscalar : ∀ X : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) H).coaction X uH = (((m + 1 : ℕ) : ℂ) * X.trace) • uH)
    (hlower : ∀ X : symmetricMatrices (Fin m), H.obj.lieAction
      ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower X)) uH = 0)

local notation "Z" => (lemma47SplitInducingCoefficient e d hd he (m + 1) k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H))
local notation "x" => (orig e d)
local notation "N" => (complementaryWallTimes x (axes e S)).card
local notation "Flag" => Option (Fin (N + 1))
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "Cf" => prescribedFineCoefficient e d hd he S s href Z

local notation:max "idx" i:arg a:arg => (Option.some (complementaryFineIndex e d S i a))
local notation:max "V₁" i:arg a:arg v:arg =>
  (prescribedWallRelativeStandardModule e d hd he S s href Z i a t ((v : Ray).val : ℂ))
local notation:max "res₁" i:arg a:arg v:arg =>
  (prescribedWallRestrictionMap e d hd he S s href Z i a t ((v : Ray).val : ℂ)).toLinearMap
local notation:max "st₁" i:arg a:arg v:arg =>
  (prescribedAdjacentStage e d hd he S s href Z t i a ((v : Ray).val : ℂ))

set_option maxHeartbeats 1600000 in
include hH hHpos huH hscalar hlower hk₂ ht in
/-- For every nonnegative parameter, a nonzero relative
intertwiner has a normalization on each prescribed lowest type.
The two isomorphisms of the inducing spaces retain the same
compact frame at evaluation. -/
theorem prescribed_enlarged_normalization
    (hRelScalar : RelativeLowestScalarStatement)
    (ord : PrescribedRayOrder e d S t)
    (v : Ray) (i : Fin N) (T : V₁ i false v ⟶ V₁ i true v) (hT : T ≠ 0) :
    ∃ z : ℂ, z ≠ 0 ∧ PrescribedAdjacentLowestNormalization e d hd he S s href Z i t
      (v.val : ℂ) k (z • T) := by
  have h := hRelScalar e d hd he
    (m + 1) (Nat.lt_succ_self _) (m + 1) k hk hk₂ H hH hHpos uH huH hscalar hlower
    (st₁ i false v) (st₁ i true v)
    (Cf (idx i false)).equiv.symm (Cf (idx i true)).equiv.symm
    ((Cf (idx i false)).identifies e d) ((Cf (idx i true)).identifies e d)
    (prescribed_adjacent_exponent e d hd he S s href Z t ht v i false)
    (prescribed_adjacent_exponent e d hd he S s href Z t ht v i true)
    (ord.positive_opposition s v i) T hT
  exact prescribed_normalize_active e d hd he S s href Z t v i k T h.choose
    h.choose_spec.1 h.choose_spec.2

end ClassicalFPP.SectionFour
