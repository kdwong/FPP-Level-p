import AlgebraicFPP.UnitarySplitAxes
import AlgebraicFPP.FibreBasisUnit

/-! Conjugation of the labelled matrix inclusion to a split inclusion. -/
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

/-- The actual change of basis of the summand, from its reversed
split axes to its definite axes. -/
def changeBlockBasis : GeneralLinearGroup (Fin (m)) ℂ :=
  Fibre.blockUnit (blockAxes σ k hs) (Q.splitAxes k)
    Q.splitBasis.val (Q.splitBasis⁻¹).val Q.basis_respects Q.inverse_respects
    Q.splitBasis.mul_inv Q.splitBasis.inv_mul

def splitInclusion : (N) →ₗ⁅ℂ⁆ Q.levi :=
  (Q.blockInclusion σ k hs).comp (conjugateBasis (Q.changeBlockBasis k σ hs)).symm.toLieHom

theorem splitInclusion_matrix (X : N) :
    Q.splitCoordinates (Q.splitInclusion k σ hs X).val =
      Fibre.extend (Q.splitAxes k) X := by
  let a := Q.changeBlockBasis k σ hs
  change (Q.splitBasis : M)⁻¹ *
      Q.blockRealization.matrix (Q.blockRealization.inclusion (blockAxes σ k hs)
        (a.val * X * (a.val)⁻¹)) * Q.splitBasis.val = _
  rw [Matrix.inv_eq_left_inv Q.splitBasis.inv_mul,Matrix.inv_eq_left_inv a.inv_mul,
    Q.blockRealization.matrix_inclusion]
  exact Fibre.conjugate_extend (blockAxes σ k hs) (Q.splitAxes k)
    Q.splitBasis.val (Q.splitBasis⁻¹).val Q.basis_respects Q.inverse_respects
    Q.splitBasis.mul_inv Q.splitBasis.inv_mul X

theorem splitInclusion_commutes (X : Q.levi) :
    ∃ Y : N, ∀ a, ⁅Q.splitInclusion k σ hs a,X - Q.splitInclusion k σ hs Y⁆ = 0 := by
  let b := blockAxes σ k hs
  let r := Q.blockRealization
  let t := conjugateBasis (Q.changeBlockBasis k σ hs)
  refine ⟨t (r.project b X),fun a ↦ ?_⟩
  change ⁅r.inclusion b (t.symm a),X - r.inclusion b (t.symm (t (r.project b X)))⁆ = 0
  apply r.commuting
  rw [map_sub,t.symm_apply_apply,r.project_inclusion,sub_self]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
