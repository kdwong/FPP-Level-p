import ClassicalFPP.SplitFlagCircleNormalization

/-! Closed regular chambers in the split symplectic coordinates. -/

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

open AlgebraicKnappSteinFamily

/-- The real part of the parameter is nonnegative on all coroots
reversed between the two parabolics. -/
def PositiveCoroots (d d' u : Fin n → ℝ) : Prop :=
  ∀ i j, w d i < w d j → w d' j < w d' i → 0 ≤ realSplitCorootValue u i j

theorem realSplitCorootValue_nonneg_iff (u : Fin n → ℝ) (i j : Ax) :
    0 ≤ realSplitCorootValue u i j ↔ w u i ≤ w u j := by
  have hp : 0 < (if Sum.elim id id i = Sum.elim id id j then (2 : ℝ) else 1) := by
    split <;> norm_num
  rw [realSplitCorootValue, le_div_iff₀ hp, zero_mul, sub_nonneg]

theorem realSplitCorootValue_eq (u u' : Fin n → ℝ) (i j : Ax)
    (h : w u j - w u i = w u' j - w u' i) :
    realSplitCorootValue u i j = realSplitCorootValue u' i j := by
  rw [realSplitCorootValue, realSplitCorootValue, h]

variable {I V : Type} {grade : I → Fin n → ℝ} {u : V → Fin n → ℝ}

theorem positiveCoroots_iff (v : V) (a t : I) :
    PositiveCoroots (grade a) (grade t) (u v) ↔
      InPositiveCone (fun a ↦ w (grade a)) (fun v ↦ w (u v)) v a t :=
  ⟨fun h i j hi hj ↦ (realSplitCorootValue_nonneg_iff _ _ _).mp (h i j hi hj),
   fun h i j hi hj ↦ (realSplitCorootValue_nonneg_iff _ _ _).mpr (h i j hi hj)⟩

theorem PositiveCoroots.trans {a t z : I} {v : V}
    (same : ∀ i j p q, w (grade i) p = w (grade i) q ↔ w (grade j) p = w (grade j) q)
    (h : PositiveCoroots (grade a) (grade t) (u v))
    (h' : PositiveCoroots (grade t) (grade z) (u v)) :
    PositiveCoroots (grade a) (grade z) (u v) :=
  (positiveCoroots_iff v a z).mpr
    (inPositiveCone_trans (fun i ↦ w (grade i)) (fun v ↦ w (u v)) same v a t z
      ((positiveCoroots_iff v a t).mp h) ((positiveCoroots_iff v t z).mp h'))

end ClassicalFPP.SectionFour
