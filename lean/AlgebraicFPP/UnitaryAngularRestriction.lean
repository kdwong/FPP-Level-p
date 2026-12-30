import AlgebraicFPP.UnitaryAngularMatrix
import ClassicalFPP.SectionSixBorelCharacterTangent

/-! The angular differential on the compact inducing Cartan. -/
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

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q

open private ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul
  from ClassicalFPP.SectionFourUnitaryCartanDeterminant

/-- Restriction of the angular differential to a diagonal element
of the split Cartan which belongs to the compact algebra. -/
theorem angular_split_trace (hd : d.IsValid) (X : M) (t : I → ℂ)
    (ht : (Q.splitBasis : M)⁻¹ * X * (Q.splitBasis : M) = diagonal t) :
    d.angularTrace 0 X = ∑ i, (d.leviContent (Q.order i).1 : ℂ) * t i := by
  have he : d.angularTrace 0 X = (angularMatrix d * X).trace := by
    simp [UnitaryBlockDatum.angularTrace,PolarRestriction.weightedTrace,angularMatrix,
      Matrix.trace,diagonal_mul]
  rw [he,← unitarySplitBasis_trace Q.splitBasis,← ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul,ht]
  simp only [Matrix.trace,diag_apply,mul_diagonal,Q.split_angular_diagonal hd]

open SectionSix
open private ClassicalFPP.SectionSix.unitaryBorel_original_tangent
  ClassicalFPP.SectionSix.linearMap_splitCompactMatrix
  ClassicalFPP.SectionSix.unitaryCompactMatrix_tangent
  from ClassicalFPP.SectionSixBorelCharacterTangent

/-- Tangents of the compact inducing group are diagonal in the split basis. -/
theorem inducing_diagonal (Z : AlgebraicGroupLieAlgebra ℂ D) :
    unitarySplitBorelMatrix Q (Q.borelPair.inclusion Z) =
      diagonal (diag (unitarySplitBorelMatrix Q (Q.borelPair.inclusion Z))) := by
  obtain ⟨T,hT,hi⟩ := ClassicalFPP.SectionSix.unitaryBorel_original_tangent Q Z
  apply Matrix.ext
  intro i j
  by_cases he : i = j
  · subst j
    rw [diagonal_apply_eq,diag_apply]
  rw [diagonal_apply_ne _ he]
  have h : (Q.cartanRestriction.comp Q.restriction)
      (C.splitCompactMatrix Q.splitBasis i j) = 0 := by
    change C.splitCompactMatrix Q.splitBasis i j ∈
      RingHom.ker (Q.cartanRestriction.comp Q.restriction).toAlgHom.toRingHom
    rw [Q.cartanRestriction_kernel]
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨i,j,he,rfl⟩)
  have hm := ClassicalFPP.SectionSix.linearMap_splitCompactMatrix Q (tangentFunctional (ℂ ⊗[ℝ] A) T)
  rw [ClassicalFPP.SectionSix.unitaryCompactMatrix_tangent,← hi,hT] at hm
  change ((Q.splitBasis : M)⁻¹ * C.lie (Q.borelPair.inclusion Z).val *
    (Q.splitBasis : M)) i j = 0
  rw [← hm]
  change tangentFunctional D Z ((Q.cartanRestriction.comp Q.restriction)
    (C.splitCompactMatrix Q.splitBasis i j)) = 0
  rw [h,map_zero]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
