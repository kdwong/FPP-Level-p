import AlgebraicFPP.HighestGradeContraction

/-! The dual functional of a maximal line and its equivariance under the centralizer. -/
noncomputable section
open LieAlgebra CategoryTheory Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

namespace HighestGrade

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {T : Module.End ℂ V} {s : ℂ} {v : V}

/-- Projection to a maximal eigenline, normalized by its generator. -/
theorem exists_dual (h : HighestGrade T s v) (hv : v ≠ 0) :
    ∃ φ : Module.Dual ℂ V, IsDual T s v φ := by
  let M := ⨆ z ∈ {a : ℂ | a ≠ s}, T.eigenspace z
  have hd : Disjoint (T.eigenspace s) M :=
    T.eigenspaces_iSupIndep.disjoint_biSup (show s ∉ {a : ℂ | a ≠ s} by simp)
  have hn : M.mkQ v ≠ 0 := by
    intro he
    have hm : v ∈ M := by
      have h' := LinearMap.mem_ker.mpr he
      rwa [Submodule.ker_mkQ] at h'
    exact hv (Submodule.disjoint_def.mp hd v (Module.End.mem_eigenspace_iff.mpr h.1) hm)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hn
  refine ⟨φ.comp M.mkQ,hφ,?_⟩
  intro z hz y hy
  have he : z ≠ s := fun e ↦ hz.ne (congrArg Complex.re e)
  have hm : y ∈ M := Submodule.mem_iSup_of_mem z
    (Submodule.mem_iSup_of_mem he (Module.End.mem_eigenspace_iff.mpr hy))
  have hy' : M.mkQ y = 0 := LinearMap.mem_ker.mp (by rwa [Submodule.ker_mkQ])
  rw [LinearMap.comp_apply,hy',map_zero]

/-- An operator commuting with the grading and acting by a scalar
on the maximal line has the same scalar on its dual coefficient. -/
theorem IsDual.eigen {φ : Module.Dual ℂ V} (hφ : IsDual T s v φ)
    (h : HighestGrade T s v) (A : Module.End ℂ V) (hc : ∀ x, T (A x) = A (T x))
    (c : ℂ) (he : A v = c • v) (x : V) : φ (A x) = c * φ x := by
  let S := LinearMap.ker (φ.comp A - c • φ)
  have hS : ∀ y, y ∈ S := by
    apply h.2
    · exact LinearMap.mem_ker.mpr (show φ (A v) - c • φ v = 0 by rw [he,map_smul,sub_self])
    intro z hz y hy
    have ha : T (A y) = z • A y := by rw [hc,hy,map_smul]
    exact LinearMap.mem_ker.mpr (show φ (A y) - c • φ y = 0 by
      rw [hφ.2 z hz _ ha,hφ.2 z hz _ hy,smul_zero,sub_self])
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hS x))

end HighestGrade

end ClassicalFPP
