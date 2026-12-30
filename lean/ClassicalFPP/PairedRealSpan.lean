import SharedGK.Modules.Basic
import ClassicalFPP.SignedRowRoots

/-! The real span of a type D root system in signed coordinates. -/
noncomputable section
open Module LieAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionSix

variable {I J V N : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup N] [Module ℂ N] (R : RootPairing J ℂ V N) (e : Basis I ℂ V)
  (he : Set.range R.root = compactRowCoordinateRoots (Fin 0) e)

include he in
theorem typeD_real_coordinate {x : V} (hx : x ∈ R.rootSpan ℝ) (k : I) :
    (e.repr x k).im = 0 := by
  let f := Complex.imLm.comp ((e.coord k).restrictScalars ℝ)
  have h : R.rootSpan ℝ ≤ LinearMap.ker f := by
    rw [Submodule.span_le,he]
    intro y hy
    change (e.repr y k).im = 0
    rcases hy.2 with ⟨⟨i⟩,_⟩|⟨i,j,_,rfl|rfl|rfl⟩
    · exact Fin.elim0 i
    all_goals simp [Finsupp.single_apply] <;> split_ifs <;> simp
  exact LinearMap.mem_ker.mp (h hx)

include he in
/-- For at least two coordinates, the half-sum of two roots
$e_i+e_j$ and $e_i-e_j$ is the vector $e_i$. -/
theorem typeD_real_mem_rootSpan [Nontrivial I] (x : V) (hx : ∀ i, (e.repr x i).im = 0) :
    x ∈ R.rootSpan ℝ := by
  have hb (i : I) : e i ∈ R.rootSpan ℝ := by
    obtain ⟨j,hj⟩ := exists_ne i
    have hm : e i - e j ∈ Set.range R.root := by
      rw [he]
      exact ⟨sub_ne_zero.mpr (e.injective.ne hj.symm),.inr ⟨i,j,hj.symm,.inl rfl⟩⟩
    have hp : e i + e j ∈ Set.range R.root := by
      rw [he]
      exact ⟨basis_pair_sum_ne_zero e i j hj.symm,.inr ⟨i,j,hj.symm,.inr (.inl rfl)⟩⟩
    have h := (R.rootSpan ℝ).add_mem (Submodule.subset_span hp) (Submodule.subset_span hm)
    rw [show e i + e j + (e i - e j) = e i + e i by abel] at h
    have ht := (R.rootSpan ℝ).smul_mem (1/2 : ℝ) h
    rw [smul_add,← add_smul,show (1/2:ℝ) + 1/2 = 1 by norm_num,one_smul] at ht
    exact ht
  rw [← e.sum_repr x]
  apply (R.rootSpan ℝ).sum_mem
  intro i _
  have hi : e.repr x i = ((e.repr x i).re : ℂ) := Complex.ext rfl (hx i)
  have ht : ((e.repr x i).re : ℂ) • e i = (e.repr x i).re • e i :=
    IsScalarTower.algebraMap_smul (R := ℝ) ℂ _ _
  rw [hi,ht]
  exact (R.rootSpan ℝ).smul_mem _ (hb i)

end ClassicalFPP.SectionSix
