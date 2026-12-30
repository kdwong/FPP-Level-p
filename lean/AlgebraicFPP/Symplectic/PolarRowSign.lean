import AlgebraicFPP.Symplectic.PolarTranspose

/-! The involution of the two compact rows. -/

noncomputable section
open Matrix LieAlgebra
open scoped Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.PolarRestriction

variable {I : Type*} {s : I → Bool}

attribute [local instance 100] LieRing.ofAssociativeRing
variable [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

def rowSign (s : I → Bool) (i : I) : ℂ := if s i then 1 else -1

theorem rowSign_square (s : I → Bool) (i : I) : rowSign s i * rowSign s i = 1 := by
  unfold rowSign
  split <;> simp

def signs (s : I → Bool) (X : M) : M :=
  Matrix.of fun i j ↦ rowSign s i * X i j * rowSign s j

theorem signs_twice (s : I → Bool) : Function.Involutive (signs s) := by
  intro X
  ext i j
  simp only [signs,of_apply]
  rw [← mul_assoc,← mul_assoc, rowSign_square,one_mul,mul_assoc,rowSign_square,mul_one]

theorem signs_mul (s : I → Bool) (X Y : M) :
    signs s (X * Y) = signs s X * signs s Y := by
  ext i j
  simp only [signs, of_apply,Matrix.mul_apply,Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [mul_assoc]
  rw [← mul_assoc (rowSign s k) (rowSign s k), rowSign_square,one_mul]

def rowSignEquiv (s : I → Bool) : M ≃ₗ⁅ℂ⁆ M where
  toFun := signs s
  invFun := signs s
  left_inv := signs_twice s
  right_inv := signs_twice s
  map_add' X Y := by ext i j; simp only [signs,of_apply,Matrix.add_apply,mul_add,add_mul]
  map_smul' a X := by ext i j; simp only [signs,of_apply,Matrix.smul_apply,RingHom.id_apply,smul_eq_mul]; ring
  map_lie' {X Y} := by
    rw [Ring.lie_def,Ring.lie_def,← signs_mul,← signs_mul]
    ext i j
    simp only [signs,of_apply,Matrix.sub_apply,mul_sub,sub_mul]

theorem rowSignEquiv_one (s : I → Bool) : rowSignEquiv s 1 = 1 := by
  change signs s 1 = 1
  ext i j
  by_cases h : i = j
  · subst j
    simp [signs,rowSign_square]
  simp [signs,Matrix.one_apply,h]

theorem rowSignEquiv_single (s : I → Bool) (i j : I) :
    rowSignEquiv s (single i j 1) =
      if s i = s j then single i j 1 else -single i j 1 := by
  change signs s _ = _
  ext a b
  by_cases h : i = a ∧ j = b
  · obtain ⟨rfl,rfl⟩ := h
    cases hx : s i <;> cases hy : s j <;> simp [signs,rowSign,hx,hy]
  split <;> simp [signs,Matrix.single_apply,h]

theorem reindex_one (π : Equiv.Perm I) : Matrix.reindexLieEquiv π (1 : M) = 1 := by
  change (1 : M).submatrix π.symm π.symm = 1
  ext i j
  simp [Matrix.one_apply]

theorem reindex_unit (π : Equiv.Perm I) (i j : I) :
    Matrix.reindexLieEquiv π (single i j (1 : ℂ)) = single (π i) (π j) 1 :=
  Matrix.submatrix_single_equiv π.symm π.symm _ _ _

end ClassicalFPP.PolarRestriction
