import ClassicalFPP.SplitRankOneCompactTypes
import ClassicalFPP.SectionFourTrivialAdjacentLowestNormalization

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


private theorem normalize_on_vector {U D : Type} [AddCommMonoid U] [Module ℂ U]
    [AddCommMonoid D] [Module ℂ D] (ε : U →ₗ[ℂ] D) (c : ℂ) (hc : c ≠ 0)
    (v : U) (w : D) (h : ε v = c • w) : ε (c⁻¹ • v) = w := by
  rw [map_smul, h, inv_smul_smul₀ hc]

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
local notation:max "V₁" i:arg a:arg v:arg =>
  (prescribedWallRelativeStandardModule e d hd he S s href Z i a t ((v : Ray).val : ℂ))

local notation:max "ev₁" i:arg a:arg v:arg =>
  prescribedWallRelativeEvaluation e d hd he S s href Z i a t ((v : Ray).val : ℂ)
local notation:max "active" i:arg k:arg v:arg =>
  ActiveLowestVector e (s.descendingFlag (Fin.castSucc i)) (s.descendingWall i)
    (m + 1) (m + 1) k (V₁ i false v)

set_option maxHeartbeats 1500000 in
/-- The three compact normalizations at the indicated signed wall.
Each of the specified compact types has least degree in the active
factor. All evaluations take values in the original coefficient. -/
theorem prescribed_lowest_of_active (v : Ray) (i : Fin N) (k : Fin R → ℕ)
    (T : V₁ i false v ⟶ V₁ i true v)
    (h : ∀ w', active i k v w' →
      ev₁ i true v (Representations.linearMap T w') = ev₁ i false v w') :
    PrescribedAdjacentLowestNormalization e d hd he S s href Z i t (v.val : ℂ) k T := by
  constructor
  · intro p _ hroot c hc F u'
    exact h _ (.symplectic (.inr p) hroot (leastEndExtension m)
      (prescribedEndActiveEquiv e p) c hc F u')
  · intro p _ q sgn hroot hc U _ _ _ _ _ _ u₀ hu₀ F hF z
    exact h _ (.plane (.inr p) q sgn hroot (k q) (leastThreeDegree _)
      (prescribedPlaneLineFrame e q p) (prescribedPlaneLineSign e q sgn)
      (prescribedPlaneLineFrame_plane e q p) (prescribedPlaneLineFrame_line e q p)
      (prescribedPlaneLineSign_plane e q p sgn) (prescribedPlaneLineSign_line e q p sgn)
      hc u₀ hu₀ F hF z)
  · intro p _ q sgn hpq hroot C _ _ f σ h₀ h₁ hσ hσ' hc u' hu
    exact h _ (.lines (.inr p) q hpq sgn hroot (prescribedTwoLineParity q)
      (leastLineDegree_moving m p q) f σ h₀ h₁ hσ hσ' hc u' hu)


set_option maxHeartbeats 1100000 in
/-- Remove the common nonzero scalar on the active lowest type. -/
theorem prescribed_normalize_active (v : Ray) (i : Fin N) (k : Fin R → ℕ)
    (T : V₁ i false v ⟶ V₁ i true v) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ w', active i k v w' →
      ev₁ i true v (Representations.linearMap T w') = c • ev₁ i false v w') :
    ∃ z : ℂ, z ≠ 0 ∧ PrescribedAdjacentLowestNormalization e d hd he S s href Z i t
      (v.val : ℂ) k (z • T) := by
  refine ⟨c⁻¹, inv_ne_zero hc, prescribed_lowest_of_active e d hd he S s href Z t v i k _ ?_⟩
  intro w' hw
  exact normalize_on_vector (ev₁ i true v) c hc (Representations.linearMap T w')
    (ev₁ i false v w') (h w' hw)

end ClassicalFPP.SectionFour
