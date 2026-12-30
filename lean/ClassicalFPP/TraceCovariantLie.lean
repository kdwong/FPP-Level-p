import ClassicalFPP.TraceCovariant

/-! Equivariance of the matrix powers for the adjoint action. -/
noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g ι J : Type} [LieRing g] [LieAlgebra ℂ g] [Fintype J] [DecidableEq J]
local notation "Mat" => Matrix J J ℂ

namespace DualTraceFamilies
variable [Fintype ι] {L : g →ₗ⁅ℂ⁆ Matrix J J ℂ} (D : DualTraceFamilies L ι)
  {V : Type*} [AddCommGroup V] [Module ℂ V]

variable (a : g →ₗ⁅ℂ⁆ Module.End ℂ V)

private theorem lie_product {R : Type*} [Ring R] (A B C : R) :
    ⁅A,B*C⁆ = ⁅A,B⁆*C + B*⁅A,C⁆ := by
  rw [Ring.lie_def,Ring.lie_def,Ring.lie_def,sub_mul,mul_sub]
  simp only [mul_assoc]
  abel

private theorem mixed_term (T : Mat →ₗ[ℂ] Module.End ℂ V) (Z : g) (X : Mat) :
    ∑ i, a ⁅Z,D.b i⁆ * T (X * L (D.d i)) =
    - ∑ i, a (D.b i) * T (X * L ⁅Z,D.d i⁆) := by
  let f := LinearMap.mk₂ ℂ (fun Y W : g ↦ a Y * T (X * L W))
    (by intros; rw [map_add,add_mul])
    (by intros; rw [map_smul,Algebra.smul_mul_assoc])
    (by intros; rw [map_add,Matrix.mul_add,map_add,mul_add])
    (by intros; rw [map_smul,Matrix.mul_smul,map_smul,Algebra.mul_smul_comm])
  exact D.invariant f Z

/-- The adjoint action on the matrix argument agrees with the
commutator action on the enveloping algebra operators. -/
theorem power_lie (m : ℕ) (Z : g) (X : Mat) :
    ⁅a Z,D.power a m X⁆ = D.power a m ⁅L Z,X⁆ := by
  induction m generalizing X with
  | zero =>
    rw [D.power_zero,D.power_zero,Ring.lie_def,Ring.lie_def,Matrix.trace_sub,
      Matrix.trace_mul_comm,sub_self,zero_smul,Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc,mul_one,one_mul,sub_self]
  | succ m ih =>
    let T := D.power a m
    have hi (i : ι) : ⁅a Z,a (D.b i) * T (X * L (D.d i))⁆ =
        a ⁅Z,D.b i⁆ * T (X * L (D.d i)) +
        (a (D.b i) * T (⁅L Z,X⁆ * L (D.d i)) +
          a (D.b i) * T (X * L ⁅Z,D.d i⁆)) := by
      rw [lie_product,← LieHom.map_lie]
      have ht : ⁅a Z,T (X * L (D.d i))⁆ = T ⁅L Z,X * L (D.d i)⁆ := ih _
      rw [ht,lie_product,← LieHom.map_lie,map_add,mul_add]
    have hs (f : ι → Module.End ℂ V) : ⁅a Z,∑ i, f i⁆ = ∑ i, ⁅a Z,f i⁆ := by
      simp only [Ring.lie_def,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
    rw [D.power_succ,D.power_succ,hs]
    change (∑ i, ⁅a Z,a (D.b i) * T (X * L (D.d i))⁆) =
      ∑ i, a (D.b i) * T (⁅L Z,X⁆ * L (D.d i))
    simp only [hi,Finset.sum_add_distrib]
    rw [D.mixed_term a T Z X]
    abel

theorem power_lie_apply (m : ℕ) (Z : g) (X : Mat) (v : V) :
    a Z (D.power a m X v) = D.power a m ⁅L Z,X⁆ v + D.power a m X (a Z v) := by
  rw [← D.power_lie,Ring.lie_def,LinearMap.sub_apply,Module.End.mul_apply,
    Module.End.mul_apply,sub_add_cancel]

end DualTraceFamilies
end ClassicalFPP
