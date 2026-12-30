import AlgebraicFPP.Symplectic.SplitRetainedLowest
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourCentralCutSelected
import ClassicalFPP.SectionFourZeroFactorLowest

/-! The prescribed lowest type of the central selected representation. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
  (hc : centralContentValue ∘ signedContent μ ≠ 0)
  (X : HC.{0} (splitSymplecticPresentation n).pair)
  (τ : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
  (hτ : (originalNativeCompactWeightData n).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction τ)
  (hwt : (originalNativeCompactWeightData n).IsHighestWeight τ
    (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))))
  (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))

local notation "c" => centralContentValue ∘ signedContent μ
local notation "C" => centralContentBottomLayerCartan n μ hμ hc
local notation "I" => centralContentBottomLayerInput n μ hμ hc X τ hX hτ hwt
local notation "Z" => (I).selectedLevi h23
local notation "e" => zeroContentProductAxes c
local notation "r" => (contentLevelIndexSet c 0).card
local notation "c₂" => c ∘ (e).symm ∘ Sum.inr
local notation "h₂" => zeroContentProductAxes_zero_grading c
local notation "D₀" => originalNativeCompactWeightData r

variable (S : CentralContentSelectedFactors μ hμ hc
  ((centralContentBottomLayerInput n μ hμ hc X τ hX hτ hwt).selectedLevi h23))

local notation "Y₀" => zeroGradeObject (c₂) (h₂) S.W S.W_harishChandra

/-- The signed count translates the weight of the central interval
by exactly the determinant shift of the exterior axes. -/
theorem retainedRow_central {m : ℕ} (w : Fin m → ℤ) (hw : Antitone w) :
    retainedRow w centralContentValue = centralContentFactorWeight w := by
  funext i
  have he := (retainedRow_site w centralContentValue hw centralContentValue_monotone i).trans
    (centralContentFactorWeight_site w hw i).symm
  unfold site at he
  omega

/-- The actual selected central factor is irreducible and has a lowest
compact type of the prescribed central weight on the original zero axes. -/
theorem centralContentSelectedFactor_prescribed_lowest :
    (ABPTV.inCoordinates (splitSymplecticPresentation r) (Y₀)).IsIrreducible ∧ ∃ δ : CompactType (compactSymplecticCoordinateAlgebra r),
      (D₀).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) (Y₀)).coaction δ ∧
      (D₀).IsHighestWeight δ
        (originalNativeCompactWeight r (fun i ↦ (centralContentFactorWeight μ i : ℂ))) := by
  rw [← retainedRow_central μ hμ]
  exact Retained.lowest μ hμ centralContentValue centralContentValue_monotone
    centralContentValue_odd hc (Z) S

end ClassicalFPP.SectionFour
