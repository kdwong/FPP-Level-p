import ClassicalFPP.SectionFourPrescribedSplitSeries
import ClassicalFPP.SectionFourOrderedBlockGrading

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

/-- The zero Levi is constant along the ray. The fine flag
refines the exponent at all parameters and the exponent at zero
already separates the moving directions. -/
structure PrescribedRayOrder : Prop where
  moving : ∀ i j, w z₀ i < w z₀ j → w c₀ i < w c₀ j
  fine : ∀ v : Set.Ici (0 : ℝ), ∀ i j, w (u v) i < w (u v) j → w x i < w x j

theorem prescribed_flag_opposition (i j : Ax) :
    w (g lastFlag) i < w (g lastFlag) j ↔ w (g none) j < w (g none) i := by
  rw [(prescribedComplementaryFlags_endpoints e d S s).2]
  change w (-x) i < w (-x) j ↔ w x j < w x i
  have h (a : Ax) : w (-x) a = -w x a := by
    cases a <;> rfl
  rw [h, h, neg_lt_neg_iff]

include href in
theorem prescribed_initial_crossing (a b : Ax) (hab : w (g none) a < w (g none) b)
    (hba : w (g fstFlag) b < w (g fstFlag) a) : w z₀ a = w z₀ b := by
  rw [(prescribedComplementaryFlags_endpoints e d S s).1] at hba
  exact (trivialLineIntermediate_crossings x (axes e S) href a b hab).1.mp hba

theorem prescribed_adjacent_crossing (k : Fin N) (a b : Ax)
    (hab : w (g (some k.castSucc)) a < w (g (some k.castSucc)) b)
    (hba : w (g (some k.succ)) b < w (g (some k.succ)) a) : w z₀ a < w z₀ b := by
  have hh := (s.descending_comparison_reversed_iff k a b).mp ⟨hab, hba⟩
  exact ((s.wall_upper_comparison_lost k.rev a b).mp (by
    simpa only [ComplementaryWallSequence.descendingFlag, ComplementaryWallSequence.descendingWall,
      Fin.rev_castSucc] using hh)).1

include href in
theorem prescribed_initial_difference (v v' : Ray) (a b : Ax)
    (hab : w (g none) a < w (g none) b) (hba : w (g fstFlag) b < w (g fstFlag) a) :
    w (u v) a - w (u v) b = w (u v') a - w (u v') b := by
  have h := prescribed_initial_crossing e d S s href a b hab hba
  have heu (r : Ray) (i : Ax) : w (u r) i = w c₀ i + r.val * w z₀ i :=
    trivialLine_ray_weight e S t r.val i
  rw [heu, heu, heu, heu, h, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

variable {e d S t} (ord : PrescribedRayOrder e d S t)

include ord in
theorem PrescribedRayOrder.constant (v : Ray) (i j : Ax) :
    w c₀ i < w c₀ j ↔ w (u v) i < w (u v) j :=
  signed_order_along_ray (w c₀) (w z₀) (w (u v)) ord.moving v.val v.property
    (trivialLine_ray_weight e S t v.val) i j

include ord in
theorem PrescribedRayOrder.refines (i j : Ax) :
    w c₀ i < w c₀ j → w x i < w x j :=
  fun h ↦ ord.fine o i j ((ord.constant o i j).mp h)

include ord in
theorem PrescribedRayOrder.strict (v : Ray) (k : Fin N) (a b : Ax)
    (hab : w (g (some k.castSucc)) a < w (g (some k.castSucc)) b)
    (hba : w (g (some k.succ)) b < w (g (some k.succ)) a) :
    w (u v) a < w (u v) b :=
  (ord.constant v a b).mp (ord.moving a b (prescribed_adjacent_crossing e d S s k a b hab hba))

end ClassicalFPP.SectionFour
