import ClassicalFPP.SectionNineRealMatrices

/-! Compact coroots in the positive chamber of types B and D. -/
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
namespace Matrices
variable (C : Matrices D n odd)


theorem positive_root (μ : Fin n → ℕ) (α : D.h.root) (ha : 0 < (α.1 D.positiveElement).re) :
    ∃ r m, Root odd μ r m ∧ α.1.toLinear = weight C.q r := by
  obtain ⟨x,_,i,j,hij,he⟩ := exists_matrix_weight_entry C.compact.toLinearMap
    C.compact_injective C.coord C.entry α.1
  have hop : j ≠ opposite i := by rintro rfl; exact hij (C.vanishes x i)
  have hw : α.1.toLinear = C.coord i - C.coord j := LinearMap.ext he
  rw [he,C.coord_eval,C.coord_eval] at ha
  have ho : Fin odd.toNat → odd = true := by cases odd <;> simp
  rcases i with i|(i|i) <;> rcases j with j|(j|j)
  · simp [entries] at ha
  · simp [entries] at ha
    linarith [C.nonneg j]
  · refine ⟨_,_,.short j (ho i),?_⟩
    rw [hw]; simp [coord]
  · refine ⟨_,_,.short i (ho j),?_⟩
    rw [hw]; simp [coord]
  · refine ⟨_,_,.diff i j (C.order.lt_iff_gt.mp ?_),?_⟩
    · simpa [entries,sub_pos] using ha
    rw [map_sub,hw]; rfl
  · have hne : i ≠ j := by rintro rfl; exact hop rfl
    rcases lt_or_gt_of_ne hne with h|h
    · refine ⟨_,_,.sum i j h,?_⟩
      rw [hw,map_add]
      exact sub_neg_eq_add _ _
    refine ⟨_,_,.sum j i h,?_⟩
    rw [hw,map_add,add_comm]
    exact sub_neg_eq_add _ _
  · simp [entries] at ha
    linarith [C.nonneg i]
  · simp [entries] at ha
    linarith [C.nonneg i,C.nonneg j]
  refine ⟨_,_,.diff j i (C.order.lt_iff_gt.mp ?_),?_⟩
  · simp [entries] at ha
    linarith
  rw [hw,map_sub]
  change -weight C.q (axis i) - -weight C.q (axis j) = _
  abel

theorem roots (μ : Fin n → ℕ) (hm : Antitone μ)
    (α : D.h.root) (ha : 0 < (α.1 D.positiveElement).re) :
    ∃ r m, Root odd μ r m ∧ α.1.toLinear = weight C.q r ∧
      (weight C.q (row μ) (D.coroot α)).re = m := by
  obtain ⟨r,m,hr,he⟩ := C.positive_root μ α ha
  refine ⟨r,m,hr,he,?_⟩
  have hc : (weight C.q (row μ) (D.coroot α)).re * (r ⬝ᵥ r) = 2 * (row μ ⬝ᵥ r) :=
    C.traceCoordinates.coroot α he (row μ)
  cases hr with
  | diff i j h =>
    rw [Short.norm (.diff i j h.ne),dotProduct_sub,dot_axis,dot_axis] at hc
    rw [Nat.cast_sub (hm h.le)]
    unfold TypeC.row at *
    linarith
  | sum i j h =>
    rw [Short.norm (.sum i j h.ne),dotProduct_add,dot_axis,dot_axis] at hc
    rw [Nat.cast_add]
    unfold TypeC.row at *
    linarith
  | short i _ =>
    simpa [TypeC.row] using hc

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
