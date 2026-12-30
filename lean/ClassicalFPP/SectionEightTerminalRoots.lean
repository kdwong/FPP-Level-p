import ClassicalFPP.SectionEightTerminalTrace
import ClassicalFPP.SectionEightScalarElement
import ClassicalFPP.SectionEightSplitCentralizer
import ClassicalFPP.ComplexRankOnePrimitive

/-! The two rows of roots on the last two or three coordinates. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "L" => C.defining
local notation "V₀" => ((C.scalarElement : P.k) : 𝔤)

open SectionSix

theorem positive_same_sign (i j k l : Fin n) :
    ⁅C.positivePlane i j,C.positivePlane k l⁆ = 0 := by
  apply C.defining_injective
  rw [LieHom.map_lie,map_zero,Ring.lie_def]
  change (C.phi (C.positivePlane i j)).val * (C.phi (C.positivePlane k l)).val -
    (C.phi (C.positivePlane k l)).val * (C.phi (C.positivePlane i j)).val = 0
  simp only [positivePlane,C.phi.apply_symm_apply]
  apply sub_eq_zero.mpr
  trans 0
  · apply paired_product_zero <;> simp [opposite]
  symm
  apply paired_product_zero <;> simp [opposite]

theorem negative_same_sign (i j k l : Fin n) :
    ⁅C.negativePlane i j,C.negativePlane k l⁆ = 0 := by
  apply C.defining_injective
  rw [LieHom.map_lie,map_zero,Ring.lie_def]
  change (C.phi (C.negativePlane i j)).val * (C.phi (C.negativePlane k l)).val -
    (C.phi (C.negativePlane k l)).val * (C.phi (C.negativePlane i j)).val = 0
  simp only [negativePlane,C.phi.apply_symm_apply]
  apply sub_eq_zero.mpr
  trans 0
  · apply paired_product_zero <;> simp [opposite]
  symm
  apply paired_product_zero <;> simp [opposite]


variable (hd : n = 2*(r+1)+δ)
local notation "j₀" => Fin.last r
local notation "a" => planeFirst hd (j₀)
local notation "b" => planeSecond hd (j₀)
local notation "E" => C.splitPositive hd (j₀)
local notation "F" => C.splitNegative hd (j₀)
local notation "T" => ((C.splitCoroot hd (j₀) : P.k) : 𝔤)
local notation "W" => C.splitAxis hd (j₀)

def firstIndex (i : Fin 2 × Fin δ) : Fin n := ⟨2*r + i.1.val, by omega⟩
def extraIndex (i : Fin 2 × Fin δ) : Fin n := ⟨2*(r+1) + i.2.val, by omega⟩

theorem first_extra (i j : Fin 2 × Fin δ) : firstIndex hd i ≠ extraIndex hd j := by
  simp only [firstIndex,extraIndex,ne_eq,Fin.mk.injEq]
  omega

theorem terminal_indices (i : Fin 2 × Fin δ) :
    (firstIndex hd i = a ∨ firstIndex hd i = b) ∧
      extraIndex hd i ≠ a ∧ extraIndex hd i ≠ b := by
  simp only [firstIndex,extraIndex,planeFirst,planeSecond,Fin.val_last,Fin.mk.injEq,ne_eq]
  omega

theorem terminal_pair (i j : Fin 2 × Fin δ) :
    C.rowForm (C.positivePlane (firstIndex hd i) (extraIndex hd i))
      (C.negativePlane (firstIndex hd j) (extraIndex hd j)) =
        if i = j then 1 else 0 := by
  have h : (firstIndex hd i = firstIndex hd j ∧ extraIndex hd i = extraIndex hd j) ↔ i = j := by
    simp only [firstIndex,extraIndex,Fin.mk.injEq,add_right_inj,
      Fin.val_inj,Prod.ext_iff]
  have hn : ¬ (extraIndex hd i = firstIndex hd j ∧ firstIndex hd i = extraIndex hd j) :=
    fun he ↦ first_extra hd i j he.2
  simp only [C.rowForm_dual,if_neg hn,sub_zero,h]

theorem terminal_weights (i : Fin 2 × Fin δ) :
    C.coords (C.splitCoroot hd j₀) (firstIndex hd i) +
      C.coords (C.splitCoroot hd j₀) (extraIndex hd i) = 1 ∧
    C.coords (C.planeCoroot (firstIndex hd i) (extraIndex hd i)) a +
      C.coords (C.planeCoroot (firstIndex hd i) (extraIndex hd i)) b = 1 := by
  obtain ⟨hi,h₁,h₂⟩ := terminal_indices hd i
  have hab := planeFirst_ne_planeSecond hd j₀
  rcases hi with hi|hi <;>
    simp [splitCoroot,planeCoroot,Pi.single_apply,hi,hab,hab.symm,h₁,h₂,h₁.symm,h₂.symm]

end ClassicalFPP.SectionEight.StarCoordinates
