import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalUnpaired
import AlgebraicFPP.SpinRealFrame

/-! Matrix of the unpaired axis before the change to paired coordinates. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 620000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open SectionSeven.Axes SectionSeven.Axes.RealFrame

variable (E I F K : Type) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

private theorem at_single {J : Type} [Fintype J] [DecidableEq J]
    (A B : Matrix J J ℂ) (i j k r : J) :
    (A * Matrix.single i j (1 : ℂ) * B : Matrix J J ℂ) k r = A k i * B j r := by
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same,mul_one]
  · intro x _ h
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h,zero_mul]
  · simp

theorem unpaired_axis_conjugate (u : E × F) :
    orthogonalCompactBasisInverse E I F K *
      (-symmetricUnit (.inl (.inl u.1)) (.inr (.inl u.2))) *
        orthogonalCompactBasis E I F K =
      signatureUnpairedCrossMatrix ((-Complex.I) • Pi.single u (1 : ℂ)) := by
  rcases u with ⟨e,f⟩
  rw [symmetricUnit, mul_neg, neg_mul, mul_add, add_mul]
  apply Matrix.ext
  rintro ((i|i)|(i|i)) ((j|j)|(j|j)) <;>
    simp only [Matrix.neg_apply,Matrix.add_apply,at_single] <;>
    simp [orthogonalCompactBasis,orthogonalCompactBasisInverse,compactRowBasis,
      compactRowBasisInverse,signatureUnpairedCrossMatrix,Matrix.one_apply,
      Pi.single_apply, Prod.mk.injEq, eq_comm, and_comm] <;>
    (try split_ifs) <;> simp_all <;> grind

#print axioms unpaired_axis_conjugate
end ClassicalFPP.SectionSix
