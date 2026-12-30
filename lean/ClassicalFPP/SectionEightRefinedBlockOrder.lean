import ClassicalFPP.SectionEightRefinedEntries
import ClassicalFPP.SectionEightUnitaryCentres
import ClassicalFPP.UnitaryBlockInduction

/-! The order of the refined entries agrees with the order of the inducing blocks. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 2800
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionFour SectionSix CompactFactor

variable {n d : ℕ} {t : ℤ} {S : Sites (Fin n)}
open DiagonalChamber
namespace Sites
variable (S : Sites (Fin n)) (a : ℝ)
local notation "J" => Fin n ⊕ Fin n
local notation "z₁" => (fun i ↦ (Sites.unitaryGrade S i : ℂ))
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "v" => DiagonalChamber.entry (Sites.componentGrade S a)
variable (ha : 0 < a)
  (B : UnitaryBlockDatum (contentLevelIndexSet S.unitaryGrade a).card
    (contentLevelIndexSet S.unitaryGrade (-a)).card) (hB : B.IsValid)
  (δ : ℝ)
  (ht : ∀ i, (S.radius (contentLevelIndex S.unitaryGrade a i) : ℝ) / 2 =
    unitaryTopSite B.lowestWeight i + δ)
  (hb : ∀ j, (S.radius (contentNegativeLevelIndex S.unitaryGrade a j) : ℝ) / 2 =
    unitaryBottomSite B.lowestWeight j + δ)
local notation "j₀" => Sites.componentAxis S a

include ha hB ht hb

theorem refined_block_entry (i : Fin (p₀ + q₀)) :
    (v) ((j₀) i) = (B.block (B.coordinateBlock i)).content - S.componentShift a ha δ := by
  rw [S.axis_component_entry a ha]
  obtain ⟨h₁,h₂⟩ := S.component_centres a ha B δ hB ht hb
  unfold UnitaryBlockDatum.coordinateBlock
  cases finSumFinEquiv.symm i with
  | inl k => exact h₁ k
  | inr k => exact h₂ k

theorem refined_block_order (i k : Fin (p₀ + q₀)) :
    (v) ((j₀) i) < (v) ((j₀) k) ↔ B.coordinateBlock i < B.coordinateBlock k := by
  rw [S.refined_block_entry a ha B hB δ ht hb,S.refined_block_entry a ha B hB δ ht hb,
    sub_lt_sub_iff_right]
  exact hB.2.1.lt_iff_lt

end Sites

end ClassicalFPP.SectionEight
