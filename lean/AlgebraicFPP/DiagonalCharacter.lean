import AlgebraicFPP.UnitaryAngularWeight

/-! Determination of a scalar action by the diagonal matrices. -/
noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 430000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace DiagonalCharacter
attribute [local instance 100] LieRing.ofAssociativeRing
variable {I V k : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
  [LieRing k] [LieAlgebra ℂ k]

/-- Twice the off-diagonal part of a matrix is a sum of
double commutators with the diagonal matrix units. -/
theorem off_diagonal (X : Matrix I I ℂ) :
    (∑ i : I, ⁅diagonal (Pi.single i (1:ℂ)),⁅diagonal (Pi.single i (1:ℂ)),X⁆⁆) =
      (2:ℂ) • (X - diagonal X.diag) := by
  ext a b
  rw [Matrix.sum_apply,Matrix.smul_apply,Matrix.sub_apply]
  by_cases hab : a = b
  · subst b
    rw [diagonal_apply_eq,diag_apply,sub_self,smul_zero]
    apply Finset.sum_eq_zero
    intro i _
    rw [Ring.lie_def,Matrix.sub_apply,diagonal_mul,mul_diagonal,mul_comm,sub_self]
  rw [diagonal_apply_ne _ hab,sub_zero]
  have h (i : I) :
      ⁅diagonal (Pi.single i (1:ℂ)),⁅diagonal (Pi.single i (1:ℂ)),X⁆⁆ a b =
        (if i = a then X a b else 0) + (if i = b then X a b else 0) := by
    simp only [Ring.lie_def,Matrix.sub_apply,diagonal_mul,mul_diagonal]
    by_cases ha : i = a
    · subst i
      simp [hab,Ne.symm hab]
    by_cases hb : i = b
    · subst i
      simp [hab,Ne.symm hab]
    simp [ha,hb,Ne.symm ha,Ne.symm hb]
  simp only [h,Finset.sum_add_distrib]
  simp [two_smul,two_mul]

/-- A scalar action of a matrix Lie algebra containing the full
diagonal agrees on every element with the action of its diagonal part. -/
theorem diagonal_action (L : k →ₗ⁅ℂ⁆ Matrix I I ℂ) (hL : Function.Injective L)
    (hd : ∀ d, ∃ T, L T = diagonal d)
    (ρ : k →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V) (hv : ∀ T, ∃ z : ℂ, ρ T v = z • v)
    (X Y : k) (hy : L Y = diagonal (L X).diag) :
    ρ X v = ρ Y v := by
  choose T ht using hd
  have h : (∑ i : I, ⁅T (Pi.single i 1),⁅T (Pi.single i 1),X⁆⁆) = (2:ℂ) • (X-Y) := by
    apply hL
    rw [map_sum,map_smul,map_sub,hy,← off_diagonal]
    simp only [LieHom.map_lie,ht]
  have hb (A B : k) : ρ ⁅A,B⁆ v = 0 := by
    obtain ⟨a,ha⟩ := hv A
    obtain ⟨b,hb⟩ := hv B
    rw [LieHom.map_lie,Ring.lie_def,LinearMap.sub_apply,Module.End.mul_apply,
      Module.End.mul_apply,hb,ha,map_smul,map_smul,ha,hb,smul_comm,sub_self]
  have he : (2:ℂ) • (ρ X v - ρ Y v) = 0 := by
    rw [← LinearMap.sub_apply,← map_sub,← LinearMap.smul_apply,← map_smul,← h,
      map_sum,LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ hb _ _
  exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left (by norm_num))

end DiagonalCharacter

end ClassicalFPP
