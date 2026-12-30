import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! Components of a fixed vector in distinct eigenspaces. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP
set_option autoImplicit false
set_option maxHeartbeats 480000

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]

/-- Let $a$ commute with $D$. If $a$ fixes a linear combination of
eigenvectors of $D$ having distinct eigenvalues, then $a$ fixes each
summand with nonzero coefficient. -/
theorem fixed_eigencomponents (D a : Module.End ℂ V)
    (ha : ∀ v, D (a v) = a (D v))
    (w : ι → V) (z c : ι → ℂ) (hz : Function.Injective z)
    (hw : ∀ i, D (w i) = z i • w i)
    (hf : a (∑ i, c i • w i) = ∑ i, c i • w i) (i : ι) (hc : c i ≠ 0) :
    a (w i) = w i := by
  let x (j : ι) := c j • (a (w j) - w j)
  have hmem (j : ι) : x j ∈ D.eigenspace (z j) := by
    apply Submodule.smul_mem
    apply Module.End.mem_eigenspace_iff.mpr
    rw [map_sub,ha,hw,map_smul,smul_sub]
  have hsum : ∑ j, x j = 0 := by
    rw [map_sum] at hf
    simp only [map_smul] at hf
    simp only [x,smul_sub,Finset.sum_sub_distrib,hf,sub_self]
  have he : x i = -(∑ j ∈ Finset.univ.erase i, x j) := by
    rw [eq_neg_iff_add_eq_zero,Finset.add_sum_erase _ _ (Finset.mem_univ i),hsum]
  have hi : iSupIndep (fun j ↦ D.eigenspace (z j)) := D.eigenspaces_iSupIndep.comp hz
  have hx : x i = 0 := by
    apply Submodule.disjoint_def.mp (hi i) (x i) (hmem i)
    rw [he]
    apply Submodule.neg_mem
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    exact Submodule.mem_iSup_of_mem j
      (Submodule.mem_iSup_of_mem (Finset.mem_erase.mp hj).1 (hmem j))
  exact sub_eq_zero.mp ((smul_eq_zero.mp hx).resolve_left hc)

end ClassicalFPP
