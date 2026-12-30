import AlgebraicFPP.UnitaryDefiniteUnits
import AlgebraicFPP.UnitarySplitCompact

/-! The real involution on paired noncompact matrix units. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1401000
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

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
open UnitaryDeterminant
variable (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "a₀" => paired d Q.order k

open private ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul
  from ClassicalFPP.SectionFourUnitaryCartanDeterminant

theorem split_real_conjugation (X : g) :
    Q.splitCoordinates (F.conjugation.lie X) =
      -(d.splitGram Q.order * (Q.splitCoordinates X).conjTranspose * d.splitGram Q.order) := by
  have hG : d.splitGram Q.order =
      (Q.splitBasis : M)⁻¹ * unitarySignatureMatrix p q * (Q.splitBasis : M) := by
    rw [Matrix.inv_eq_left_inv Q.orthonormal,Q.hermitian]
  have hc : (Q.splitCoordinates X).conjTranspose =
      (Q.splitBasis : M)⁻¹ * (C.lie X).conjTranspose * (Q.splitBasis : M) := by
    change ((Q.splitBasis : M)⁻¹ * C.lie X * (Q.splitBasis : M)).conjTranspose = _
    rw [Matrix.inv_eq_left_inv Q.orthonormal,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  change (Q.splitBasis : M)⁻¹ * C.lie (F.conjugation.lie X) * (Q.splitBasis : M) = _
  rw [C.lieConjugation,hG,hc,ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul,
    ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul,mul_neg,neg_mul]

/-- Real conjugation interchanges the two opposite noncompact matrix
units and transposes the pair of indices. -/
theorem definite_conjugate {s : ℂ} (hs : s*s = 1) (i j : Fin (r)) :
    F.conjugation.lie (Q.definiteUnit k (-s) s i j).val =
      (Q.definiteUnit k s (-s) j i).val := by
  have hs' : star s = s := by
    have he : (s - 1) * (s + 1) = 0 := by linear_combination hs
    rcases mul_eq_zero.mp he with h|h
    · rw [sub_eq_zero.mp h,star_one]
    · rw [eq_neg_of_add_eq_zero_left h,star_neg,star_one]
  have he : ((a₀).unit (-s) s i j).conjTranspose = (a₀).unit s (-s) j i := by
    rw [(a₀).unit_expansion,(a₀).unit_expansion]
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_single,star_one,star_neg,star_inv₀,star_ofNat,star_mul,hs']
    module
  apply (show Function.Injective (fun z : g ↦ Q.splitCoordinates z) from
    Q.splitCoordinates.injective)
  dsimp only
  rw [Q.split_real_conjugation,Q.split_definiteUnit k,Q.split_definiteUnit k,he]
  obtain ⟨hl,hr⟩ := gram_unit d Q.order k hs (show (-s)*(-s) = 1 by simpa using hs) j i
  rw [hl,smul_mul_assoc,hr,smul_smul,mul_neg,hs,neg_smul,one_smul,neg_neg]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
