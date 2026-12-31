import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOtherCommutation

/-! All even and odd rotations on the zero level commute with the wall grading. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading.PairedLines
open SectionSeven SectionSeven.Axes SectionSeven.PlaneEnd Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {r : ℕ} {J I : Type} [Fintype J] [DecidableEq J] [Fintype I]
  {i : Fin r} {z : Fin r → ℝ} (R : PairedLines (Fin r × Bool) J)

def off (i : Fin r) (p : J) : Prop :=
  ∀ n, n ≠ i → ∀ b, R.u (n,b) ≠ p ∧ R.v (n,b) ≠ p

theorem off_zero {p q : J} (h : z i = 0) (hp : R.off i p) (hq : R.off i q) :
    ⁅R.grade z,skewUnit p q⁆ = 0 := by
  rw [Ring.lie_def,sub_eq_zero,grade,Matrix.sum_mul,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases e : n = i
  · rw [e,h,Complex.ofReal_zero,zero_smul,Matrix.zero_mul,Matrix.mul_zero]
  rw [Matrix.smul_mul,Matrix.mul_smul,block,Matrix.sum_mul,Matrix.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  obtain ⟨hu,hv⟩ := hp n e b
  obtain ⟨hu',hv'⟩ := hq n e b
  simp [axis,symmetricUnit,skewUnit,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,
    matrix_unit_prod,hu,hv,hu',hv',hu.symm,hv.symm,hu'.symm,hv'.symm]

theorem off_even (i : Fin r) (a : Bool) : R.off i (R.u (i,a)) :=
  fun n h b ↦ ⟨fun e ↦ h (Prod.mk.inj (R.u.injective e)).1,(R.disjoint _ _).symm⟩

theorem off_odd (e : PairedAxes r I) (odd : I ↪ J)
    (he : ∀ k, odd (e k) = R.v k) (hdis : ∀ k t, R.u k ≠ odd t)
    (s : I) (hs : s ∈ endAxes e i) : R.off i (odd s) := by
  intro n h b
  refine ⟨hdis _ _,?_⟩
  rw [←he]
  exact fun x ↦ (endAxes_spec e i).mp hs n h b (odd.injective x)

#print axioms off_zero
#print axioms off_odd
end ClassicalFPP.OrdinaryGrading.PairedLines
