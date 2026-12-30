import AlgebraicFPP.UnitarySplitSummand
import AlgebraicFPP.FibreWeightedTrace

/-! The lower triangular condition and trace in the reversed split axes. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

open PolarRestriction
variable (k : Fin d.length)
local notation "m" => (d.block k).topSize + (d.block k).bottomSize
local notation "I" => Fin (p + q)
local notation "M" => UnitaryMatrixLie p q
local notation "N" => Matrix (Fin (m)) (Fin (m)) ℂ

variable (σ : d.SplitSlot ≃ (Fin p ⊕ Fin q))
  (hs : ∀ i, Sum.elim d.topBlock d.bottomBlock (σ i) = i.1)

theorem axis_exists (i : I) (hi : Q.splitHeight i = (k.val : ℝ)) :
    ∃ j, (Q.splitAxes k j).val = i :=
  ⟨(Q.splitAxes k).symm ⟨i,hi⟩,congrArg Subtype.val ((Q.splitAxes k).apply_symm_apply ⟨i,hi⟩)⟩

/-- A lower triangular element in reversed split coordinates lies in
the prescribed Borel of the block Levi. -/
theorem splitInclusion_borel (X : N) (hx : ∀ i j, i < j → X i j = 0) :
    (Q.splitInclusion k σ hs X).val ∈ Q.borel := by
  refine (Q.borel_entries _).mpr ⟨(Q.splitInclusion k σ hs X).property,?_⟩
  intro i j hij
  change Q.splitCoordinates (Q.splitInclusion k σ hs X).val i j = 0
  rw [Q.splitInclusion_matrix]
  have hX := Fibre.extend_inside (Q.splitAxes k) X
  by_cases hi : Q.splitHeight i = (k.val : ℝ)
  · by_cases hj : Q.splitHeight j = (k.val : ℝ)
    · obtain ⟨a,rfl⟩ := Q.axis_exists k i hi
      obtain ⟨b,rfl⟩ := Q.axis_exists k j hj
      rw [Fibre.extend_axis]
      have he : b.rev.val < a.rev.val := by
        let pos (u : d.SplitSlot) := u.2.val
        change pos (Q.order (Q.splitAxes k b).val) < pos (Q.order (Q.splitAxes k a).val) at hij
        rw [Q.order_axis,Q.order_axis] at hij
        exact hij
      exact hx a b (by simpa only [← Fin.lt_def,Fin.rev_lt_rev] using he)
    exact hX.2 j hj i
  exact hX.1 i hi j

theorem splitInclusion_trace (X : N) :
    (C.lie (Q.splitInclusion k σ hs X).val).trace = X.trace := by
  let Y := (Q.splitInclusion k σ hs X).val
  have ht : (Q.splitCoordinates Y).trace = (C.lie Y).trace := by
    change ((Q.splitBasis : M)⁻¹ * C.lie Y * Q.splitBasis.val).trace = _
    rw [Matrix.inv_eq_left_inv Q.splitBasis.inv_mul,Matrix.trace_mul_comm,← Matrix.mul_assoc,
      Q.splitBasis.mul_inv,one_mul]
  exact ht.symm.trans ((congrArg Matrix.trace (Q.splitInclusion_matrix k σ hs X)).trans
    (Fibre.extend_trace _ _))

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
