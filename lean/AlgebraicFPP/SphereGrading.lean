import SharedGK.Modules.Basic
import AlgebraicFPP.SphereParabolic
import ClassicalFPP.SplitAdjointParabolic

/-! The nonnegative adjoint subalgebra in orthogonal rank one. -/

noncomputable section
open Module LieAlgebra
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular.Sphere.OrthogonalFrame

set_option autoImplicit false
set_option maxRecDepth 3200
set_option maxHeartbeats 620000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open NormalizedData

variable {g ι : Type} [LieRing g] [LieAlgebra ℂ g] (F : OrthogonalFrame ι g)

/-- The frame spans the ambient Lie algebra, with the bracket of
boosts normalized for signature $(d+1,1)$. -/
structure Full : Prop where
  nonzero : F.X none ≠ 0
  boosts : ∀ i j, ⁅F.X i,F.X j⁆ = -F.J i j
  span : Submodule.span ℂ (Set.range F.X ∪ Set.range (Function.uncurry F.J)) = ⊤

def positive (i : ι) : g := F.X (some i) - F.J none (some i)

theorem axial_rotation (i : ι) :
    ⁅F.X none,F.J none (some i)⁆ = -F.X (some i) := by
  rw [← lie_skew (F.X none) _, F.rotates]
  simp

theorem axial_transverse (i j : ι) :
    ⁅F.X none,F.J (some i) (some j)⁆ = 0 := by
  rw [← lie_skew (F.X none) _, F.rotates]
  simp

theorem axial_positive (h : F.Full) (i : ι) :
    ⁅F.X none,F.positive i⁆ = F.positive i := by
  rw [positive, lie_sub, h.boosts, F.axial_rotation]
  abel

private theorem graded_mem (H V : g) (r : ℝ) (hr : 0 ≤ r) (he : ⁅H,V⁆ = (r : ℂ) • V) :
    V ∈ nonnegativeAdjointSubalgebra H :=
  Submodule.mem_iSup_of_mem ⟨r,hr⟩ (End.mem_eigenspace_iff.mpr he)

theorem axial_mem : F.X none ∈ nonnegativeAdjointSubalgebra (F.X none) :=
  graded_mem _ _ 0 le_rfl (by simp)

theorem transverse_mem (i j : ι) :
    F.J (some i) (some j) ∈ nonnegativeAdjointSubalgebra (F.X none) :=
  graded_mem _ _ 0 le_rfl (by rw [F.axial_transverse]; simp)

theorem positive_mem (h : F.Full) (i : ι) :
    F.positive i ∈ nonnegativeAdjointSubalgebra (F.X none) :=
  graded_mem _ _ 1 zero_le_one (by rw [F.axial_positive h]; simp)

/-- The endomorphism $1+\operatorname{ad}H$ annihilates the opposite
root space and has image in the span of the indicated generators. -/
theorem shifted_mem (h : F.Full) (v : g) :
    v + ⁅F.X none,v⁆ ∈ Submodule.span ℂ (sphereGenerators F) := by
  let S := Submodule.span ℂ (sphereGenerators F)
  have hh : F.X none ∈ S := Submodule.subset_span (Or.inl rfl)
  have hn (i : ι) : F.positive i ∈ S := Submodule.subset_span (Or.inr (Or.inl ⟨i,rfl⟩))
  have hm (i j : ι) : F.J (some i) (some j) ∈ S :=
    Submodule.subset_span (Or.inr (Or.inr ⟨i,j,rfl⟩))
  have hv : v ∈ Submodule.span ℂ (Set.range F.X ∪ Set.range (Function.uncurry F.J)) := by
    rw [h.span]
    exact Submodule.mem_top
  change v + ⁅F.X none,v⁆ ∈ S
  induction hv using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    rw [lie_add,add_add_add_comm]
    exact S.add_mem hx hy
  | smul a x _ hx =>
    rw [lie_smul,← smul_add]
    exact S.smul_mem a hx
  | mem x hx =>
    rcases hx with ⟨i,rfl⟩ | ⟨⟨i,j⟩,rfl⟩
    · cases i with
      | none => simpa using hh
      | some i =>
        rw [h.boosts,← sub_eq_add_neg]
        exact hn i
    change F.J i j + ⁅F.X none,F.J i j⁆ ∈ S
    cases i <;> cases j
    · simp [F.diagonal]
    · rename_i j
      rw [F.axial_rotation,← sub_eq_add_neg,← neg_sub]
      exact S.neg_mem (hn j)
    · rename_i i
      rw [F.skew _ none,lie_neg,F.axial_rotation,neg_neg,add_comm,← sub_eq_add_neg]
      exact hn i
    · rename_i i j
      rw [F.axial_transverse,add_zero]
      exact hm i j

theorem nonnegative_le_span (h : F.Full) :
    (nonnegativeAdjointSubalgebra (F.X none)).toSubmodule ≤
      Submodule.span ℂ (sphereGenerators F) := by
  refine iSup_le fun r v hv ↦ ?_
  have he : ⁅F.X none,v⁆ = (r.val : ℂ) • v := End.mem_eigenspace_iff.mp hv
  have hn : 1 + (r.val : ℂ) ≠ 0 := by
    have : 1 + r.val ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one r.property).ne'
    exact_mod_cast this
  have hm := F.shifted_mem h v
  rw [he] at hm
  have eq : v + (r.val : ℂ) • v = (1 + (r.val : ℂ)) • v := by rw [add_smul,one_smul]
  rw [eq] at hm
  exact (Submodule.smul_mem_iff _ hn).mp hm

end ClassicalFPP.OrdinaryInduction.Angular.Sphere.OrthogonalFrame
