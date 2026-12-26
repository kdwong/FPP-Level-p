import ClassicalFPP.SectionFourOriginalNativeCompactAction
import ClassicalFPP.PairTensor

/-! The full native unitary tangent, adjoint, and real-form matrices. -/

noncomputable section
open Matrix LieAlgebra WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate Classical

set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private theorem coactComponent_matrix {A V I : Type*} [CommRing A] [HopfAlgebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [Fintype I] [DecidableEq I]
    (c : TauCeti.Comodule ℂ A V) (b : Module.Basis I ℂ V) (t : A →ₗ[ℂ] ℂ) :
    LinearMap.toMatrix b b (letI := c; coactComponent t) =
      (letI := c; coefficientMatrix (C := A) b).map t := by
  letI := c
  ext i j
  rw [LinearMap.toMatrix_apply, coactComponent_apply, coact_basis_eq_sum_coefficientMatrix]
  simp [Finsupp.single_apply, eq_comm]

private theorem pairModule_point_adjoint_matrix
    {A G I : Type*} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing G] [LieAlgebra ℂ G] {P : PairCoordinates A G}
    (X : GKModule P) [Fintype I] [DecidableEq I] (b : Module.Basis I ℂ X.V)
    (k : WithConv (A →ₐ[ℂ] ℂ)) (Y : G) :
    LinearMap.toMatrix b b (X.action (atPoint k.ofConv P.adjoint Y)) =
      LinearMap.toMatrix b b (atPoint k.ofConv X.coaction) * LinearMap.toMatrix b b (X.action Y) *
        LinearMap.toMatrix b b (atPoint (k⁻¹).ofConv X.coaction) := by
  rw [← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul]
  congr 1
  apply LinearMap.ext
  intro v
  change X.action (atPoint k.ofConv P.adjoint Y) v =
    atPoint k.ofConv X.coaction (X.action Y (atPoint (k⁻¹).ofConv X.coaction v))
  rw [X.atPoint_action, ← atPoint_convMul, mul_inv_cancel, atPoint_convOne]

variable (p q : ℕ) (a : ℝ) (ha : 0 < a)
local notation "B" => ℂ ⊗[ℝ] compactFactorCoordinateAlgebra p q a
local notation "P" => originalRotationLeviPair (p + q) (compactFactorSignedLevel p q a)
  (compactFactorAlgebraicPointsSeparate p q a ha)
local notation "X" => originalNativePositiveDefiningModule p q a ha
local notation "b" => originalNativePositiveDefiningBasis p q a ha
local notation "𝒞" => originalNativeUnitaryCompactCoordinates p q a ha

private theorem native_coefficientMatrix :
    (letI := (X).coaction; coefficientMatrix (C := B) (b)) =
      (originalNativeCompactUnit p q a ha).val := by
  ext i j
  apply compactFactorAlgebraicPointsSeparate p q a ha
  intro f
  have h := coactComponent_matrix (X).coaction (b) f.toLinearMap
  have hp := originalNativeDefining_compact_coordinates p q a ha (toConv f)
  exact congrFun (congrFun (h.symm.trans hp) i) j

/-- The native Lie equivalence differentiates the exact native compact entries. -/
theorem originalNativePositiveLieEquiv_inclusion
    (D : AlgebraicGroupLieAlgebra ℂ B) :
    originalNativePositiveLieEquiv p q a ha ((P).inclusion D) =
      unitaryBlockDiagonal
        (fun i j ↦ tangentFunctional B D ((𝒞).topEntry i j))
        (fun i j ↦ tangentFunctional B D ((𝒞).bottomEntry i j)) := by
  have h : originalNativePositiveLieEquiv p q a ha ((P).inclusion D) =
      (originalNativeCompactUnit p q a ha).val.map (tangentFunctional B D) := by
    rw [← originalNativePositiveDefining_action_matrix, (X).differential D,
      coactComponent_matrix, native_coefficientMatrix]
  rw [h, originalNativeCompactUnit_coordinates]
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;>
    simp [Matrix.map_apply, Matrix.submatrix_apply, unitaryBlockDiagonal, Matrix.fromBlocks]

/-- The native Lie equivalence intertwines the actual compact adjoint
action with conjugation by the exact native compact matrix points. -/
theorem originalNativePositiveLieEquiv_adjoint
    (k : WithConv (B →ₐ[ℂ] ℂ)) (Y : originalRotationLeviLie (p + q)
      (compactFactorSignedLevel p q a)) :
    originalNativePositiveLieEquiv p q a ha (atPoint k.ofConv (P).adjoint Y) =
      unitaryBlockDiagonal ((𝒞).points k).1.val ((𝒞).points k).2.val *
        originalNativePositiveLieEquiv p q a ha Y *
          unitaryBlockDiagonal (((𝒞).points k).1⁻¹).val (((𝒞).points k).2⁻¹).val := by
  rw [← originalNativePositiveDefining_action_matrix,
    pairModule_point_adjoint_matrix (X) (b), originalNativePositiveDefining_action_matrix,
    originalNativeDefining_compact_coordinates, originalNativeDefining_compact_coordinates,
    originalNativeCompactUnit_points, originalNativeCompactUnit_points]
  rw [show (𝒞).points k⁻¹ = ((𝒞).points k)⁻¹ from (𝒞).points.map_inv k]
  rfl

theorem signedSymplecticSignMatrix_compactFactorSigns :
    signedSymplecticSignMatrix (compactFactorSigns p q) = unitarySignatureMatrix p q := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;>
    simp [signedSymplecticSignMatrix, compactFactorSigns, compactFactorSignedLevel,
      unitarySignatureMatrix, unitaryBlockDiagonal, Matrix.fromBlocks, Matrix.diagonal_apply,
      Matrix.one_apply, Matrix.neg_apply, finSumFinEquiv.injective.eq_iff] <;>
    first
    | (split_ifs <;> norm_num)
    | (intro he; have hv := congrArg Fin.val he
       simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
       omega)

/-- The original real Lie involution is the standard native unitary real form. -/
theorem originalNativePositiveLieEquiv_conjugation
    (Y : originalRotationLeviLie (p + q) (compactFactorSignedLevel p q a)) :
    originalNativePositiveLieEquiv p q a ha
      (originalRotationLeviConjugation (p + q) (compactFactorSignedLevel p q a) Y) =
      -(unitarySignatureMatrix p q *
        (originalNativePositiveLieEquiv p q a ha Y).conjTranspose * unitarySignatureMatrix p q) := by
  rw [originalNativePositiveLieEquiv_apply, originalPositiveFactorLieEquiv_conjugation,
    originalNativePositiveLieEquiv_apply]
  simp only [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.conjTranspose_neg,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.diagonal_transpose,
    signedSymplecticSignMatrix, Matrix.conjTranspose_transpose_eq_transpose_conjTranspose]
  rw [show Matrix.diagonal (fun i ↦ ((compactFactorSigns p q i : ℝ) : ℂ)) =
    unitarySignatureMatrix p q from signedSymplecticSignMatrix_compactFactorSigns p q]
  simp only [Matrix.mul_assoc]

end ClassicalFPP.SectionFour
