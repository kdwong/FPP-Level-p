import ClassicalFPP.SplitSymplecticEndMatrixCovariance
import ClassicalFPP.SplitSymplecticEndRaisedTargetCovariance
import ClassicalFPP.SectionFourSymmetricDeterminant
import ClassicalFPP.SectionFourSymplecticRadical

/-! The explicit symmetric-matrix target in the actual symplectic Lie algebra. -/

noncomputable section

open Matrix Representation
open scoped BigOperators Matrix

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SplitSymplecticEnd

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [LinearOrder I]

def endTargetSymmetricMatrix (v : I → ℂ) (j : I) :
    ClassicalFPP.SectionFour.symmetricMatrices I :=
  ⟨endTargetMatrix v j, endTargetMatrix_symmetric v j⟩

theorem endTargetSymmetricMatrix_add (v w : I → ℂ) (j : I) :
    endTargetSymmetricMatrix (v + w) j =
      endTargetSymmetricMatrix v j + endTargetSymmetricMatrix w j := by
  apply Subtype.ext
  ext a b
  simp only [endTargetSymmetricMatrix, endTargetMatrix,
    Pi.add_apply, Submodule.coe_add, Matrix.add_apply]
  split_ifs <;> ring

theorem endTargetSymmetricMatrix_smul (c : ℂ) (v : I → ℂ) (j : I) :
    endTargetSymmetricMatrix (c • v) j =
      c • endTargetSymmetricMatrix v j := by
  apply Subtype.ext
  ext a b
  simp only [endTargetSymmetricMatrix, endTargetMatrix,
    Pi.smul_apply, Submodule.coe_smul, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The upper-right symmetric block, with the manuscript's factor two. -/
def upperRightSymmetricLieMap :
    ClassicalFPP.SectionFour.symmetricMatrices I →ₗ[ℂ]
      LieAlgebra.Symplectic.sp I ℂ :=
  (ClassicalFPP.SectionFour.symplecticUpper (I := I)).comp
    ((2 : ℂ) • LinearMap.id)

theorem upperRightSymmetricLieMap_apply
    (B : ClassicalFPP.SectionFour.symmetricMatrices I) :
    upperRightSymmetricLieMap B =
      ⟨upperRight B.val, upperRight_mem_symplectic B.val B.property⟩ := rfl

/-- The restriction of the symplectic Lie action to upper-right blocks. -/
def upperRightSymmetricAction {S : Type*} [AddCommGroup S] [Module ℂ S]
    (Γ : LieAlgebra.Symplectic.sp I ℂ →ₗ⁅ℂ⁆ Module.End ℂ S) :
    ClassicalFPP.SectionFour.symmetricMatrices I →ₗ[ℂ] Module.End ℂ S :=
  Γ.toLinearMap.comp upperRightSymmetricLieMap

theorem endTargetSymmetricMatrix_unitary_congruence
    (g : Matrix.unitaryGroup I ℂ) (v : I → ℂ) (j : I) :
    (∑ a, (g⁻¹).val a j •
      ClassicalFPP.SectionFour.symmetricCongruence g.val
        (endTargetSymmetricMatrix v a)) =
      endTargetSymmetricMatrix (g.val *ᵥ v) j := by
  apply Subtype.ext
  simpa only [Submodule.coe_sum, Submodule.coe_smul,
    ClassicalFPP.SectionFour.symmetricCongruence_val,
    endTargetSymmetricMatrix] using
    endTargetMatrix_unitary_congruence g v j

/-- The raised vector defined from the symmetric-matrix action. -/
def raisedSymmetricVector {S : Type*} [AddCommGroup S] [Module ℂ S]
    (Q : ClassicalFPP.SectionFour.symmetricMatrices I →ₗ[ℂ] Module.End ℂ S)
    (T : (I → ℂ) →ₗ[ℂ] S) (v : I → ℂ) : S :=
  ∑ j, Q (endTargetSymmetricMatrix v j) (T (Pi.single j 1))

theorem raisedSymmetricVector_add {S : Type*} [AddCommGroup S] [Module ℂ S]
    (Q : ClassicalFPP.SectionFour.symmetricMatrices I →ₗ[ℂ] Module.End ℂ S)
    (T : (I → ℂ) →ₗ[ℂ] S) (v w : I → ℂ) :
    raisedSymmetricVector Q T (v + w) =
      raisedSymmetricVector Q T v + raisedSymmetricVector Q T w := by
  unfold raisedSymmetricVector
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [endTargetSymmetricMatrix_add, map_add, LinearMap.add_apply]

theorem raisedSymmetricVector_smul {S : Type*} [AddCommGroup S] [Module ℂ S]
    (Q : ClassicalFPP.SectionFour.symmetricMatrices I →ₗ[ℂ] Module.End ℂ S)
    (T : (I → ℂ) →ₗ[ℂ] S) (c : ℂ) (v : I → ℂ) :
    raisedSymmetricVector Q T (c • v) = c • raisedSymmetricVector Q T v := by
  unfold raisedSymmetricVector
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [endTargetSymmetricMatrix_smul, map_smul, LinearMap.smul_apply]

def raisedSymmetricLinearMap {S : Type*} [AddCommGroup S] [Module ℂ S]
    (Q : ClassicalFPP.SectionFour.symmetricMatrices I →ₗ[ℂ] Module.End ℂ S)
    (T : (I → ℂ) →ₗ[ℂ] S) : (I → ℂ) →ₗ[ℂ] S where
  toFun := raisedSymmetricVector Q T
  map_add' := raisedSymmetricVector_add Q T
  map_smul' := raisedSymmetricVector_smul Q T

theorem raisedSymmetricVector_unitary_covariant
    {S : Type*} [AddCommGroup S] [Module ℂ S]
    (A : ℕ) (π : Representation ℂ (Matrix.unitaryGroup I ℂ) S)
    (Q : ClassicalFPP.SectionFour.symmetricMatrices I →ₗ[ℂ] Module.End ℂ S)
    (T : (I → ℂ) →ₗ[ℂ] S)
    (hT : ∀ g w, π g (T w) = T (endCompactSourceRepresentation A g w))
    (hQ : ∀ g B s, π g (Q B s) =
      Q (ClassicalFPP.SectionFour.symmetricCongruence g.val B) (π g s))
    (g : Matrix.unitaryGroup I ℂ) (v : I → ℂ) :
    π g (raisedSymmetricVector Q T v) =
      raisedSymmetricVector Q T (endCompactTargetRepresentation A g v) := by
  have hs (j : I) :
      π g (T (Pi.single j 1)) =
        g.val.det ^ A •
          ∑ a, (g⁻¹).val j a • T (Pi.single a 1) := by
    rw [hT, endCompactSource_basis_action, map_smul, map_sum]
    simp only [map_smul]
  have hcore :
      π g (raisedSymmetricVector Q T v) =
        g.val.det ^ A • raisedSymmetricVector Q T (g.val *ᵥ v) := by
    unfold raisedSymmetricVector
    rw [map_sum]
    calc
      (∑ j, π g (Q (endTargetSymmetricMatrix v j)
          (T (Pi.single j 1)))) =
          ∑ j, Q (ClassicalFPP.SectionFour.symmetricCongruence g.val
            (endTargetSymmetricMatrix v j))
              (π g (T (Pi.single j 1))) := by
              apply Finset.sum_congr rfl
              intro j _
              exact hQ g _ _
      _ = ∑ j, g.val.det ^ A •
          ∑ a, (g⁻¹).val j a •
            Q (ClassicalFPP.SectionFour.symmetricCongruence g.val
              (endTargetSymmetricMatrix v j))
              (T (Pi.single a 1)) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [hs, map_smul, map_sum]
            simp only [map_smul]
      _ = g.val.det ^ A •
          ∑ a, Q (endTargetSymmetricMatrix (g.val *ᵥ v) a)
            (T (Pi.single a 1)) := by
            rw [← Finset.smul_sum, Finset.sum_comm]
            apply congrArg (g.val.det ^ A • ·)
            apply Finset.sum_congr rfl
            intro a _
            let L : ClassicalFPP.SectionFour.symmetricMatrices I →ₗ[ℂ] S :=
              { toFun := fun B => Q B (T (Pi.single a 1))
                map_add' := by intro B C; simp
                map_smul' := by intro c B; simp }
            change (∑ j, (g⁻¹).val j a •
              L (ClassicalFPP.SectionFour.symmetricCongruence g.val
                (endTargetSymmetricMatrix v j))) =
              L (endTargetSymmetricMatrix (g.val *ᵥ v) a)
            calc
              (∑ j, (g⁻¹).val j a •
                L (ClassicalFPP.SectionFour.symmetricCongruence g.val
                  (endTargetSymmetricMatrix v j))) =
                  L (∑ j, (g⁻¹).val j a •
                    ClassicalFPP.SectionFour.symmetricCongruence g.val
                      (endTargetSymmetricMatrix v j)) := by
                    rw [map_sum]
                    apply Finset.sum_congr rfl
                    intro j _
                    rw [map_smul]
              _ = L (endTargetSymmetricMatrix (g.val *ᵥ v) a) := by
                    exact congrArg L (endTargetSymmetricMatrix_unitary_congruence g v a)
  rw [endCompactTargetRepresentation_apply]
  exact hcore.trans (raisedSymmetricVector_smul Q T _ _).symm

theorem endTargetAmbientAction_eq_raisedSymmetric
    {S : Type*} [AddCommGroup S] [Module ℂ S]
    (Γ : LieAlgebra.Symplectic.sp I ℂ →ₗ⁅ℂ⁆ Module.End ℂ S)
    (T : (I → ℂ) →ₗ[ℂ] S) (v : I → ℂ) :
    endTargetAmbientAction Γ T v =
      raisedSymmetricVector (upperRightSymmetricAction Γ) T v := by
  unfold endTargetAmbientAction raisedSymmetricVector
  apply Finset.sum_congr rfl
  intro j _
  rfl

/-- The raised target for the symplectic Lie action is a compact intertwiner
provided the Lie action obeys the adjoint covariance on upper-right blocks. -/
def endTargetAmbientIntertwiningMap
    {S : Type*} [AddCommGroup S] [Module ℂ S]
    (A : ℕ) (π : Representation ℂ (Matrix.unitaryGroup I ℂ) S)
    (Γ : LieAlgebra.Symplectic.sp I ℂ →ₗ⁅ℂ⁆ Module.End ℂ S)
    (T : (I → ℂ) →ₗ[ℂ] S)
    (hT : ∀ g w, π g (T w) = T (endCompactSourceRepresentation A g w))
    (hΓ : ∀ g B s, π g (Γ (upperRightSymmetricLieMap B) s) =
      Γ (upperRightSymmetricLieMap
        (ClassicalFPP.SectionFour.symmetricCongruence g.val B)) (π g s)) :
    (endCompactTargetRepresentation A).IntertwiningMap π := by
  let Q := upperRightSymmetricAction Γ
  have hQ : ∀ g B s, π g (Q B s) =
      Q (ClassicalFPP.SectionFour.symmetricCongruence g.val B) (π g s) := hΓ
  exact (raisedSymmetricLinearMap Q T).intertwiningMap_of_isIntertwiningMap
    (endCompactTargetRepresentation A) π
    (by intro g v; exact
      (raisedSymmetricVector_unitary_covariant A π Q T hT hQ g v).symm)

theorem endTargetAmbientIntertwiningMap_apply
    {S : Type*} [AddCommGroup S] [Module ℂ S]
    (A : ℕ) (π : Representation ℂ (Matrix.unitaryGroup I ℂ) S)
    (Γ : LieAlgebra.Symplectic.sp I ℂ →ₗ⁅ℂ⁆ Module.End ℂ S)
    (T : (I → ℂ) →ₗ[ℂ] S)
    (hT : ∀ g w, π g (T w) = T (endCompactSourceRepresentation A g w))
    (hΓ : ∀ g B s, π g (Γ (upperRightSymmetricLieMap B) s) =
      Γ (upperRightSymmetricLieMap
        (ClassicalFPP.SectionFour.symmetricCongruence g.val B)) (π g s))
    (v : I → ℂ) :
    endTargetAmbientIntertwiningMap A π Γ T hT hΓ v =
      endTargetAmbientAction Γ T v := by
  exact (endTargetAmbientAction_eq_raisedSymmetric Γ T v).symm

end ClassicalFPP.SplitSymplecticEnd
