import SharedGK.Modules.Basic
import AlgebraicFPP.SphereRotation

/-! The commutator of the compact Casimir with a boost. -/

noncomputable section
open Module
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular.Sphere

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 3200

attribute [local instance 100] LieRing.ofAssociativeRing

namespace OrthogonalFrame

variable {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℂ V]
  (F : OrthogonalFrame ι (End ℂ V))

local notation "dimK" => (Fintype.card ι : ℂ)

private theorem sum_first (k : Option ι) :
    (∑ i, ∑ j, if i = k then symmetricProduct (F.J i j) (F.X j) else 0) =
      ∑ j, symmetricProduct (F.J k j) (F.X j) := by
  rw [Finset.sum_comm]
  simp

private theorem sum_second (k : Option ι) :
    (∑ i, ∑ j, if j = k then symmetricProduct (F.J i j) (F.X i) else 0) =
      -(∑ i, symmetricProduct (F.J k i) (F.X i)) := by
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [F.skew i k, symmetricProduct, symmetricProduct, neg_mul, mul_neg, neg_add]

theorem casimir_boost (k : Option ι) :
    ⁅F.casimir,F.X k⁆ = -∑ j, symmetricProduct (F.J k j) (F.X j) := by
  simp only [casimir,smul_lie,sum_lie,product_lie,F.rotates,symmetricProduct_sub,
    symmetricProduct_ite,Finset.sum_sub_distrib]
  rw [F.sum_first,F.sum_second]
  module

private theorem sum_commutators (k : Option ι) :
    (∑ j, (F.J k j * F.X j - F.X j * F.J k j)) = -dimK • F.X k := by
  simp only [← LieRing.of_associative_ring_bracket, F.rotates, if_pos rfl]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ,Fintype.card_option,Nat.cast_add,Nat.cast_one]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  module

theorem commutator_right (k : Option ι) :
    ⁅F.casimir,F.X k⁆ =
      dimK • F.X k - (2 : ℂ) • ∑ j, F.X j * F.J k j := by
  rw [F.casimir_boost]
  have h := F.sum_commutators k
  rw [Finset.sum_sub_distrib,sub_eq_iff_eq_add] at h
  simp only [symmetricProduct, Finset.sum_add_distrib]
  rw [h]
  module

theorem commutator_left (k : Option ι) :
    ⁅F.casimir,F.X k⁆ =
      -dimK • F.X k - (2 : ℂ) • ∑ j, F.J k j * F.X j := by
  have h := F.sum_commutators k
  rw [Finset.sum_sub_distrib,sub_eq_iff_eq_add] at h
  rw [F.commutator_right,h]
  module

/-- The four operator commutators used in the moment calculation
follow from the compact rotation relations. -/
theorem casimir_relations : F.actions.CasimirRelations := by
  refine ⟨fun i j ↦ F.skew (some i) (some j), F.actions_bracket,
    fun i ↦ F.casimir_rotation none (some i),
    fun i j ↦ F.casimir_rotation (some i) (some j), ?_, ?_⟩
  · intro x
    have h := F.commutator_right none
    rw [F.casimir_eq,Fintype.sum_option,F.diagonal,mul_zero,zero_add] at h
    have hx := LinearMap.congr_fun h x
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.sum_apply,
      Module.End.mul_apply] at hx
    exact hx
  · intro i x
    have h := F.commutator_left (some i)
    have hy : F.J none (some i) * F.X none =
        F.X (some i) + F.X none * F.J none (some i) := by
      rw [← sub_eq_iff_eq_add, ← LieRing.of_associative_ring_bracket,F.rotates]
      simp
    rw [F.casimir_eq,Fintype.sum_option,F.skew _ none,neg_mul,hy] at h
    have hx := LinearMap.congr_fun h x
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.neg_apply,LinearMap.add_apply,
      LinearMap.sum_apply,Module.End.mul_apply] at hx
    refine hx.trans ?_
    dsimp only [actions]
    module

end OrthogonalFrame
end ClassicalFPP.OrdinaryInduction.Angular.Sphere
