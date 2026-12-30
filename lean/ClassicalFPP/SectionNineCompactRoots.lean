import ClassicalFPP.SectionNineMatrices
import ClassicalFPP.SectionNineTrace

/-! The positive compact roots in symplectic matrix coordinates. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeC
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
open ClassicalFPP.SectionSeven ClassicalFPP.SectionEight Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "J" => Fin n ⊕ Fin n

namespace Matrices
variable (C : Matrices D n)

theorem positive_root (α : D.h.root) (ha : 0 < (α.1 D.positiveElement).re) :
    ∃ a : Fin n → ℝ, Positive a ∧ α.1.toLinear = weight C.q a := by
  obtain ⟨_,_,i,j,_,he⟩ := exists_matrix_weight_entry C.compact.toLinearMap
    C.compact_injective C.coord C.entry α.1
  have hw : α.1.toLinear = C.coord i - C.coord j := LinearMap.ext he
  rw [he,C.coord_eval,C.coord_eval] at ha
  rcases i with i|i <;> rcases j with j|j
  · refine ⟨_,.diff i j (C.order.lt_iff_gt.mp ?_),?_⟩
    · simpa [diagonalEntries,sub_pos] using ha
    rw [map_sub,hw]
    rfl
  · refine ⟨_,.sum i j,?_⟩
    rw [map_add,hw]
    exact sub_neg_eq_add _ _
  · have hi := C.positive i
    have hj := C.positive j
    simp [diagonalEntries] at ha
    linarith
  refine ⟨_,.diff j i (C.order.lt_iff_gt.mp ?_),?_⟩
  · simp [diagonalEntries] at ha
    linarith
  rw [map_sub,hw]
  change -weight C.q (axis i) - -weight C.q (axis j) = _
  abel

theorem trace_pair (T Y : D.h) :
    (C.compact T.val * C.compact Y.val).trace = 2 * ∑ j, C.q T j * C.q Y j := by
  change (C.phi T.val.val * C.phi Y.val.val).trace = _
  rw [C.diagonal,C.diagonal]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Matrix.diagonal_apply_eq,
    Fintype.sum_sum_type, diagonalEntries, Sum.elim_inl, Sum.elim_inr,Pi.neg_apply,neg_mul_neg]
  ring


def traceCoordinates : TraceCoordinates D n (J) :=
  ⟨C.q,C.compact,C.compact_injective,C.coord,C.entry,C.trace_pair⟩

theorem coroot (α : D.h.root) {a : Fin n → ℝ} (ha : α.1.toLinear = weight C.q a)
    (x : Fin n → ℝ) : (weight C.q x (D.coroot α)).re * (a ⬝ᵥ a) = 2 * (x ⬝ᵥ a) :=
  C.traceCoordinates.coroot α ha x

end Matrices
end TypeC
end ClassicalFPP.SectionNine
