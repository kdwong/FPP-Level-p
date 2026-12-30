import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryCompactBlockGrading
import AlgebraicFPP.Symplectic.BlockBasisChange

/-! The compact Cartan fixes the diagonal grading in the split basis. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "M" => UnitaryMatrixLie p q
local notation "A₁" => (ℂ ⊗[ℝ] A)

open ABPTV BlockInductionCoordinates
namespace BlockRestrictions
variable {s : d.StandardSplitBasis} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (W : C.BlockRestrictions d s.matrix B D)

open private ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul
  from ClassicalFPP.SectionFourUnitaryCartanDeterminant

local notation "O" => compactPullback P W.restriction
local notation "O₁" => compactPullback (O) W.cartanRestriction

def splitLie (C : UnitaryMatrixCoordinates F) (s : d.StandardSplitBasis) : g ≃ₗ⁅ℂ⁆ M :=
  C.lie.trans (conjugateBasis s.matrix)

def splitHeight (s : d.StandardSplitBasis) (i : Fin (p+q)) : ℝ :=
  -((s.order i).2.val : ℝ)

def splitElement (C : UnitaryMatrixCoordinates F) (s : d.StandardSplitBasis) : g :=
  (splitLie C s).symm (diagonal fun i ↦ (splitHeight s i : ℂ))

theorem splitElement_entries :
    splitLie C s (splitElement C s) = diagonal fun i ↦ (splitHeight s i : ℂ) :=
  (splitLie C s).apply_symm_apply _

theorem split_adjoint_matrix (k : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) (x : g) :
    splitLie C s (atPoint k.ofConv P.adjoint x) =
      (C.splitCompactMatrix s.matrix).map k.ofConv * splitLie C s x *
        (C.splitCompactMatrix s.matrix).map (k⁻¹).ofConv := by
  rw [unitarySplitCompactMatrix_eval,unitarySplitCompactMatrix_eval]
  change (s.matrix : M)⁻¹ * C.lie (atPoint k.ofConv P.adjoint x) * (s.matrix : M) =
    _ * ((s.matrix : M)⁻¹ * C.lie x * (s.matrix : M)) * _
  rw [adjoint_matrix,ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul,
    ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul]

theorem split_matrix_inverse (k : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) :
    (C.splitCompactMatrix s.matrix).map k.ofConv *
      (C.splitCompactMatrix s.matrix).map (k⁻¹).ofConv = 1 := by
  rw [unitarySplitCompactMatrix_eval,unitarySplitCompactMatrix_eval,
    ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul]
  have e : C.compactCoordinateMatrix.map k.ofConv *
      C.compactCoordinateMatrix.map (k⁻¹).ofConv = 1 :=
    (C.compactMatrix_mul k k⁻¹).symm.trans
      ((congrArg (fun y : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) ↦
        C.compactCoordinateMatrix.map y.ofConv) (_root_.mul_inv_cancel k)).trans C.compactMatrix_one)
  rw [e,mul_one]
  exact Matrix.nonsing_inv_mul (s.matrix : M) ((Matrix.isUnit_iff_isUnit_det _).mp s.matrix.isUnit)

theorem split_fixed :
    (O₁).adjoint.coact (splitElement C s) = splitElement C s ⊗ₜ[ℂ] (1 : D) := by
  apply tensor_eq_of_algebraicPoints W.split_points
  intro f
  rw [LinearMap.tensorComponent_tmul,AlgHom.toLinearMap_apply,map_one,one_smul]
  change atPoint (toConv f).ofConv (O₁).adjoint _ = _
  rw [compactPullback_point,compactPullback_point]
  apply (splitLie C s).injective
  let k := pointPullback W.restriction (pointPullback W.cartanRestriction (toConv f))
  change splitLie C s (atPoint k.ofConv P.adjoint (splitElement C s)) = splitLie C s (splitElement C s)
  rw [split_adjoint_matrix (C := C) (s := s),splitElement_entries]
  apply diagonal_conjugation (split_matrix_inverse (C := C) (s := s) k)
  intro i j h
  have hn : i ≠ j := fun e ↦ h (congrArg (fun l ↦ (splitHeight s l : ℂ)) e)
  have hz : W.cartanRestriction (W.restriction (C.splitCompactMatrix s.matrix i j)) = 0 := by
    change C.splitCompactMatrix s.matrix i j ∈
      RingHom.ker (W.cartanRestriction.comp W.restriction).toAlgHom.toRingHom
    rw [W.cartanRestriction_kernel]
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨i,j,hn,rfl⟩)
  change f (W.cartanRestriction (W.restriction (C.splitCompactMatrix s.matrix i j))) = 0
  rw [hz,map_zero]

theorem block_fixed_split :
    (O₁).adjoint.coact (blockElement C d) = blockElement C d ⊗ₜ[ℂ] (1 : D) := by
  change TensorProduct.map (LinearMap.id : g →ₗ[ℂ] g) W.cartanRestriction.toCoalgHom.toLinearMap
    ((O).adjoint.coact (blockElement C d)) = _
  rw [W.block_fixed,TensorProduct.map_tmul,LinearMap.id_apply]
  change _ ⊗ₜ[ℂ] W.cartanRestriction 1 = _
  rw [map_one]

end BlockRestrictions

end UnitaryMatrixCoordinates

end ClassicalFPP
