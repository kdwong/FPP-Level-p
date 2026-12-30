import AlgebraicFPP.RealPositiveCartan

/-! The angular grading in type A over the reals is obtained by
discarding the rows of lengths zero and one. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n

def shiftedRow (v : Fin n → ℝ) (i : Fin n) := max (v i - 1) 0
def angularRow (v : Fin n → ℝ) (i : Fin n) := shiftedRow v i / 2

theorem shiftedRow_nonneg (v : Fin n → ℝ) (i) : 0 ≤ shiftedRow v i := le_max_right _ _

theorem shiftedRow_antitone (hv : Antitone v) : Antitone (shiftedRow v) := by
  intro i j hij
  exact max_le_max (sub_le_sub (hv hij) (le_refl (1 : ℝ))) le_rfl

theorem angular_nonneg (v : Fin n → ℝ) (i) : 0 ≤ angularRow v i :=
  div_nonneg (shiftedRow_nonneg v i) (by norm_num)

theorem angular_antitone (hv : Antitone v) : Antitone (angularRow v) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (shiftedRow_antitone hv hij) (by norm_num)

theorem plane_half (v : Fin n → ℝ) (i : J) :
    planeEntries (angularRow v) i = planeEntries (shiftedRow v) i / 2 := by
  rcases i with i|i|i <;> simp [planeEntries,angularRow,neg_div]

theorem plane_order {i j : J} (hv : Antitone v) (hp : ∀ i, 0 ≤ v i)
    (h : planeEntries planeOrder j < planeEntries planeOrder i) :
    planeEntries v j ≤ planeEntries v i := by
  rcases i with i|i|i <;> rcases j with j|j|j <;>
    simp only [planeEntries,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,Pi.neg_apply] at h ⊢
  · exact le_rfl
  · exact False.elim ((planeOrder_pos j).not_gt h)
  · exact neg_nonpos.mpr (hp j)
  · exact hp i
  · exact hv (planeOrder_anti.lt_iff_gt.mp h).le
  · exact (neg_nonpos.mpr (hp j)).trans (hp i)
  · linarith [planeOrder_pos i]
  · linarith [planeOrder_pos i,planeOrder_pos j]
  · exact neg_le_neg (hv (planeOrder_anti.lt_iff_gt.mp (neg_lt_neg_iff.mp h)).le)

theorem flat_iff :
    (∀ i j : J, planeEntries (angularRow v) i = planeEntries (angularRow v) j) ↔
      ∀ i, v i ≤ 1 := by
  constructor
  · intro h i
    have he := h (.inr (.inl i)) (.inr (.inr i))
    simp only [planeEntries,Sum.elim_inr,Sum.elim_inl,Pi.neg_apply,angularRow] at he
    linarith [show v i - 1 ≤ shiftedRow v i from le_max_left _ _]
  · intro h
    have hz (i) : angularRow v i = 0 := by
      simp [angularRow,shiftedRow,max_eq_right (sub_nonpos.mpr (h i))]
    rintro (i|i|i) (j|j|j) <;> simp [planeEntries,hz]

end TypeBD
end ClassicalFPP.SectionNine
