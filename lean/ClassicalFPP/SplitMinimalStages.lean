import ClassicalFPP.SplitMinimalSeries
import ClassicalFPP.SplitFlagCircleNormalization
import ClassicalFPP.SectionFourZeroSignMinimalStages

/-! The two kinds of relative minimal flags. At a wall the full
parameter stays on the inside. At the Langlands Levi the inside
parameter is zero. -/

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


theorem splitParabolic_eq_of_order (d a : Fin n → ℝ)
    (h : ∀ i j, w d i < w d j ↔ w a i < w a j) : par d = par a := by
  apply le_antisymm
  · exact fun _ hx ↦ lemma47SplitParabolic_le_of_signed_order d a (fun i j ↦ (h i j).mpr) hx
  · exact fun _ hx ↦ lemma47SplitParabolic_le_of_signed_order a d (fun i j ↦ (h i j).mp) hx

variable (d a c : Fin n → ℝ) (f : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c) →ₐc[ℂ]
    ZeroSignCoordinateAlgebra n)
    (hf : f.comp (lemma47SplitCompactComplexRestriction c) = zeroSignRestriction n)

/-- The normalized induction from the regular refinement of the wall.
Only the order of the fine grading needs to agree with that of the
ambient standard representation. -/
def minimalWallStage (ha : Function.Injective (w a))
    (h : ∀ i j, w d i < w d j ↔ w a i < w a j)
    (hr : ∀ i j, w c i < w c j → w a i < w a j)
    (Z : Representations.{0} (zeroSignCartanPair n))
    (ν : Module.Dual ℂ (Fin n → ℂ)) : SplitStage (minimalFibre d Z) c where
  data := zeroSignStageNormalizedData c f hf (par a) (zeroSignFlag_stable a)
  twist := zeroSignFlagStageInnerCharacter a c f hf ha ν
  relative := by
    refine ⟨fun i j hij ↦ (h i j).mpr (hr i j hij), ?_, hf,
      fun _ _ _ ↦ funext fun i ↦ Fin.elim0 i, rfl⟩
    change (par a).comap (l c).incl = _
    rw [splitParabolic_eq_of_order d a h]

/-- The initial induction in the Langlands Levi is untwisted. -/
def minimalZeroStage
    (h : ∀ i j, w c i < w c j → w (zeroPrincipalSplitGrading n) i < w (zeroPrincipalSplitGrading n) j)
    (Z : Representations.{0} (zeroSignCartanPair n)) :
    SplitStage (minimalFibre (zeroPrincipalSplitGrading n) Z) c where
  data := zeroPrincipalStageNormalizedData c f hf
  twist := zeroPrincipalStageZeroCharacter c f hf
  relative := by
    refine ⟨h, ?_, hf, fun _ _ _ ↦ funext fun i ↦ Fin.elim0 i, rfl⟩
    change (zeroSplitParabolic n).comap (l c).incl = _
    rw [zeroPrincipal_parabolic_eq_splitFlag]

theorem minimalZeroStage_zero
    (h : ∀ i j, w c i < w c j → w (zeroPrincipalSplitGrading n) i < w (zeroPrincipalSplitGrading n) j)
    (Z : Representations.{0} (zeroSignCartanPair n)) :
    ∀ Y, (minimalZeroStage c f hf h Z).twist.differential Y = 0 := by
  intro Y
  change (0 : ℂ) * (zeroPrincipalStageNormalizedData c f hf).halfDensity.differential Y = 0
  exact zero_mul _

/-- The half turn in the active circle is precisely the diagonal
point with minus signs on the support of the root. Its value selects
the fundamental even or odd degree. -/
theorem minimalWallStage_degree (ha : Function.Injective (w a))
    (h : ∀ i j, w d i < w d j ↔ w a i < w a j)
    (hr : ∀ i j, w c i < w c j → w a i < w a j)
    (S : Finset (Fin n)) (ν : Module.Dual ℂ (Fin n → ℂ))
    {d' : Fin n → ℝ} {p q : Ax} (hw : RealSplitWall d d' c p q) :
    FundamentalCircleDegree (minimalWallStage d a c f hf ha h hr (centralSubsetSignModule S) ν)
      hw (zeroSignWallParity S p q : ℤ) := by
  refine ⟨?_, ⟨zeroSignPointOfSubset (zeroSignWallActiveAxes p q),
      zeroSignWallCirclePoint_neg_one c f hf hw.together hw.distinct, ?_⟩⟩
  · have hlt := zeroSignWallParity_lt_two S p q
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    omega
  · intro z
    rw [zpow_natCast]
    exact zeroSignWallParity_evaluation S p q z

end ClassicalFPP.SectionFour
