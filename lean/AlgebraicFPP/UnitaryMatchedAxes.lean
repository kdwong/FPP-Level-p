import AlgebraicFPP.UnitaryBlockFibre

/-! Existence of a label-preserving enumeration in the defining coordinates. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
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

include Q in
/-- A nonzero term in the determinant of the split basis matches
each split slot with a definite axis in the same labelled block. -/
theorem exists_block_axes :
    ∃ σ : d.SplitSlot ≃ (Fin p ⊕ Fin q),
      ∀ i, Sum.elim d.topBlock d.bottomBlock (σ i) = i.1 := by
  have h : Q.splitBasis.val.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp Q.splitBasis.isUnit).ne_zero
  rw [Matrix.det_apply] at h
  obtain ⟨s,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hp : ∏ i, Q.splitBasis.val (s i) i ≠ 0 := by
    intro e
    exact hs (by rw [e,smul_zero])
  have hn (i) := Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ i)
  refine ⟨(Q.order.symm.trans s).trans finSumFinEquiv.symm,fun i ↦ ?_⟩
  change d.coordinateBlock (s (Q.order.symm i)) = i.1
  by_contra hne
  exact hn _ (Q.support _ _ (by rwa [Q.order.apply_symm_apply]))

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
