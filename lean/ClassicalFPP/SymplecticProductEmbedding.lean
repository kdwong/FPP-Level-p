import ClassicalFPP.SectionFiveQuaternionicCompactBlocks

/-! Symplectic direct sums and their unitary compact subgroups. -/

noncomputable section
open Matrix

namespace ClassicalFPP

variable {I J S : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing S]

local notation "E" => SectionFive.quaternionicCompactBlockCoordinatesRing I J S

/-- A direct sum preserves the symplectic form exactly when each summand
preserves its own symplectic form. -/
theorem symplectic_directSum_mem_iff
    (A : Matrix (I ⊕ I) (I ⊕ I) S) (B : Matrix (J ⊕ J) (J ⊕ J) S) :
    (E).symm (Matrix.fromBlocks A 0 0 B) ∈ Matrix.symplecticGroup (I ⊕ J) S ↔
      A ∈ Matrix.symplecticGroup I S ∧ B ∈ Matrix.symplecticGroup J S := by
  simp only [SymplecticGroup.mem_iff']
  rw [← (E).injective.eq_iff]
  have ht (M : Matrix ((I ⊕ J) ⊕ (I ⊕ J)) ((I ⊕ J) ⊕ (I ⊕ J)) S) :
      E M.transpose = (E M).transpose := rfl
  simp only [map_mul, ht, AlgEquiv.apply_symm_apply,
    SectionFive.quaternionicCompactBlockCoordinatesRing_J,
    Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    zero_add, add_zero, Matrix.fromBlocks_inj, true_and]

/-- The direct sum homomorphism of two symplectic groups. -/
def symplecticDirectSum :
    (Matrix.symplecticGroup I S × Matrix.symplecticGroup J S) →*
      Matrix.symplecticGroup (I ⊕ J) S where
  toFun g := ⟨(E).symm (Matrix.fromBlocks g.1.val 0 0 g.2.val),
    (symplectic_directSum_mem_iff _ _).mpr ⟨g.1.property, g.2.property⟩⟩
  map_one' := by
    apply Subtype.ext
    change (E).symm (Matrix.fromBlocks 1 0 0 1) = 1
    rw [Matrix.fromBlocks_one, map_one]
  map_mul' g h := by
    apply Subtype.ext
    change (E).symm (Matrix.fromBlocks (g.1.val * h.1.val) 0 0 (g.2.val * h.2.val)) =
      (E).symm (Matrix.fromBlocks g.1.val 0 0 g.2.val) *
        (E).symm (Matrix.fromBlocks h.1.val 0 0 h.2.val)
    rw [← map_mul]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      zero_add, add_zero]

theorem symplecticDirectSum_injective :
    Function.Injective (symplecticDirectSum (I := I) (J := J) (S := S)) := by
  intro g h he
  have hm := (E).symm.injective (congrArg Subtype.val he)
  obtain ⟨h₁, _, _, h₂⟩ := Matrix.fromBlocks_inj.mp hm
  exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)

/-- In complex coordinates the direct sum of unitary symplectic matrices
is again unitary. Thus the same homomorphism gives the compact direct sum. -/
theorem symplecticDirectSum_unitary
    (A : Matrix.symplecticGroup I ℂ) (B : Matrix.symplecticGroup J ℂ)
    (hA : A.val ∈ Matrix.unitaryGroup (I ⊕ I) ℂ)
    (hB : B.val ∈ Matrix.unitaryGroup (J ⊕ J) ℂ) :
    (symplecticDirectSum (A, B)).val ∈ Matrix.unitaryGroup ((I ⊕ J) ⊕ (I ⊕ J)) ℂ := by
  let F := SectionFive.quaternionicCompactBlockCoordinatesRing I J ℂ
  apply Matrix.mem_unitaryGroup_iff'.mpr
  apply F.injective
  have hs (M : Matrix ((I ⊕ J) ⊕ (I ⊕ J)) ((I ⊕ J) ⊕ (I ⊕ J)) ℂ) :
      F M.conjTranspose = (F M).conjTranspose := rfl
  change F (((symplecticDirectSum (A, B)).val).conjTranspose *
    (symplecticDirectSum (A, B)).val) = F 1
  have hm : F (symplecticDirectSum (A, B)).val = Matrix.fromBlocks A.val 0 0 B.val :=
    F.apply_symm_apply _
  have hA' : A.val.conjTranspose * A.val = 1 := Matrix.mem_unitaryGroup_iff'.mp hA
  have hB' : B.val.conjTranspose * B.val = 1 := Matrix.mem_unitaryGroup_iff'.mp hB
  rw [map_mul, hs, hm, map_one]
  simp only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    zero_add, add_zero, hA', hB', Matrix.fromBlocks_one]

end ClassicalFPP
