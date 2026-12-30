import AlgebraicFPP.UnitaryDeterminantCommutator

/-! The change of a scalar compact weight under a determinant. -/
noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryDeterminant
attribute [local instance 100] LieRing.ofAssociativeRing

variable {R V : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup V] [Module ℂ V]
  (ι : R →ₐ[ℂ] Module.End ℂ V) {I : Type} [Fintype I] [DecidableEq I]

/-- Infinitesimal column operations on a matrix of commuting operators. -/
def Columns (M : Matrix I I R) (T : I → I → Module.End ℂ V) : Prop :=
  ∀ i j a b, ⁅T i j,ι (M a b)⁆ = if b = i then ι (M a j) else 0

/-- A compact matrix unit annihilates the vector off the diagonal
and has the same prescribed scalar on every diagonal entry. -/
def Scalar (T : I → I → Module.End ℂ V) (c : ℂ) (v : V) : Prop :=
  ∀ i j, T i j v = if i = j then c • v else 0

open private ClassicalFPP.UnitaryDeterminant.commute_product from AlgebraicFPP.UnitaryDeterminantCommutator

theorem det_commutes (M : Matrix I I R) (T : Module.End ℂ V)
    (h : ∀ a b, ⁅T,ι (M a b)⁆ = 0) :
    ⁅T,ι M.det⁆ = 0 := by
  simp only [det_apply,Units.smul_def,map_sum,map_zsmul,lie_sum,lie_zsmul]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have he := ClassicalFPP.UnitaryDeterminant.commute_product ι T (fun i ↦ M (σ i) i) Finset.univ (fun i _ ↦ h _ _)
  rw [Ring.lie_def,he.eq,sub_self,smul_zero]

variable {ι} {M : Matrix I I R} {T : I → I → Module.End ℂ V}
  {c : ℂ} {v : V}

/-- The determinant raises the common diagonal eigenvalue by one. -/
theorem Columns.shift (h : Columns ι M T) (hv : Scalar T c v) :
    Scalar T (c + 1) (ι M.det v) := by
  intro i j
  have e := column ι M (T i j) i (fun a ↦ M a j) (h i j)
  rw [Ring.lie_def] at e
  have he := LinearMap.congr_fun e v
  simp only [LinearMap.sub_apply,Module.End.mul_apply,hv i j] at he
  by_cases hj : i = j
  · subst j
    have hu : M.updateCol i (fun a ↦ M a i) = M := by
      ext a b
      by_cases hb : b = i <;> simp [hb]
    rw [if_pos rfl,hu,map_smul] at he
    rw [if_pos rfl,add_smul,one_smul,add_comm]
    exact sub_eq_iff_eq_add.mp he
  rw [if_neg hj,map_zero,det_updateCol_eq_zero (Ne.symm hj),map_zero,LinearMap.zero_apply,
    sub_zero] at he
  rw [if_neg hj]
  exact he

/-- The corresponding change of weight for negative column operations. -/
theorem Scalar.neg {T : I → I → Module.End ℂ V} (h : Scalar T c v) :
    Scalar (fun i j ↦ -T i j) (-c) v := by
  intro i j
  simp only [LinearMap.neg_apply,h i j]
  split <;> simp

end UnitaryDeterminant

end ClassicalFPP
