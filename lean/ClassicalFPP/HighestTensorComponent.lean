import ClassicalFPP.TensorHighestWeightExtraction
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Eigenspace.Basic

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical

namespace ClassicalFPP

attribute [local instance] LieRing.ofAssociativeRing

variable {g M E I : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  [AddCommGroup E] [Module ℂ E] [Fintype I]
  [LieRingModule g M] [LieModule ℂ g M] [LieRingModule g E] [LieModule ℂ g E]

set_option maxHeartbeats 1000000 in
/-- A highest tensor has a highest component in its second factor.
One may take the component dual to a basis vector whose weight has maximal
real value among the dual basis vectors with nonzero evaluation. -/
theorem exists_highest_component_of_tensor
    (h n : LieSubalgebra ℂ g) (H : h)
    (hn : n.toSubmodule ≤ ⨆ z ∈ {z : ℂ | 0 < z.re},
      (LieAlgebra.ad ℂ g (H : g)).eigenspace z)
    (b : Module.Basis I ℂ (Module.Dual ℂ M))
    (a : I → Module.Dual ℂ h)
    (hb : ∀ (i : I) (T : h), ⁅(T : g), b i⁆ = a i T • b i)
    (χ : Module.Dual ℂ h) (t : M ⊗[ℂ] E) (ht : IsHighestWeightVector h n χ t) :
    ∃ i : I, ∃ v : E, IsHighestWeightVector h n (χ + a i) v := by
  classical
  let e := SectionFive.tensorDualHomLieEquiv (g := g) (M := M) (E := E)
  let F := e t
  have hF : F ≠ 0 := fun hf ↦ ht.1 (e.injective (hf.trans e.map_zero.symm))
  let J := Finset.univ.filter (fun i ↦ F (b i) ≠ 0)
  have hJ : J.Nonempty := by
    by_contra! hJ
    apply hF
    apply b.ext
    intro i
    have hi : ¬ F (b i) ≠ 0 := by
      intro hn
      have hm : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
      rw [hJ] at hm
      exact Finset.notMem_empty _ hm
    exact not_ne_iff.mp hi
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image J (fun i ↦ (a i H).re) hJ
  have hvi := (Finset.mem_filter.mp hi).2
  let v := F (b i)
  have hNF (x : g) (hx : x ∈ n) : ⁅x, F⁆ = 0 :=
    (e.toLieModuleHom.map_lie x t).symm.trans ((congrArg e (ht.2.2 x hx)).trans e.map_zero)
  refine ⟨i, v, hvi, (LieModule.mem_weightSpace _ _).mpr ?_, ?_⟩
  · intro T
    have he : ⁅(T : g), F⁆ = χ T • F :=
      (e.toLieModuleHom.map_lie (T : g) t).symm.trans
        ((congrArg e ((LieModule.mem_weightSpace _ _).mp ht.2.1 T)).trans (e.map_smul _ _))
    have hf := LinearMap.congr_fun he (b i)
    change ⁅(T : g), v⁆ - F ⁅(T : g), b i⁆ = χ T • v at hf
    rw [hb, map_smul] at hf
    exact (eq_add_of_sub_eq hf).trans (add_smul _ _ _).symm
  · let G : g →ₗ[ℂ] E := F.comp ((LieModule.toEnd ℂ g (Module.Dual ℂ M)).toLinearMap.flip (b i))
    have hG (z : ℂ) (hz : 0 < z.re) (x : g)
        (hx : x ∈ (LieAlgebra.ad ℂ g (H : g)).eigenspace z) : G x = 0 := by
      let w := ⁅x, b i⁆
      have hX : ⁅(H : g), x⁆ = z • x := Module.End.mem_eigenspace_iff.mp hx
      have hw : ⁅(H : g), w⁆ = (z + a i H) • w := by
        change ⁅(H : g), ⁅x, b i⁆⁆ = _
        rw [leibniz_lie, hX, hb i H, smul_lie, lie_smul, ← add_smul]
      have hcoeff (j : I) (hj : b.repr w j ≠ 0) : a j H = z + a i H := by
        let A := LieModule.toEnd ℂ g (Module.Dual ℂ M) (H : g)
        have hcoord : (b.coord j).comp A = a j H • b.coord j := by
          apply b.ext
          intro k
          change b.coord j ⁅(H : g), b k⁆ = a j H • b.coord j (b k)
          rw [hb k H, map_smul]
          by_cases he : j = k
          · subst k
            rfl
          · simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne he]
        have hl := LinearMap.congr_fun hcoord w
        change b.coord j ⁅(H : g), w⁆ = a j H * b.repr w j at hl
        rw [hw, map_smul, Module.Basis.coord_apply, smul_eq_mul] at hl
        exact (mul_right_cancel₀ hj hl).symm
      change F w = 0
      rw [← b.sum_repr w, map_sum]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : b.repr w j = 0
      · rw [hj, zero_smul, map_zero]
      · have he : F (b j) = 0 := by
          by_contra hne
          have hl := hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          rw [hcoeff j hj, Complex.add_re] at hl
          linarith
        rw [map_smul, he, smul_zero]
    have hle : (⨆ z ∈ {z : ℂ | 0 < z.re}, (LieAlgebra.ad ℂ g (H : g)).eigenspace z)
        ≤ LinearMap.ker G := iSup₂_le fun z hz x hx ↦ hG z hz x hx
    intro x hx
    have hzero : F ⁅x, b i⁆ = 0 := hle (hn hx)
    have hFx := LinearMap.congr_fun (hNF x hx) (b i)
    change ⁅x, v⁆ - F ⁅x, b i⁆ = 0 at hFx
    simpa only [hzero, sub_zero, LinearMap.zero_apply] using hFx

end ClassicalFPP
