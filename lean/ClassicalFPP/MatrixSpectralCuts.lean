import ClassicalFPP.MatrixResolution
import ClassicalFPP.SplitAdjointParabolic

/-! Spectral components for a grading in a faithful Lie representation. -/
noncomputable section
open LieAlgebra Matrix
open scoped Classical Matrix
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
namespace MatrixResolution

variable {R : MatrixResolution ι J} {d : ι → ℝ}
  {g : Type*} [LieRing g] [LieAlgebra ℂ g] {L : g →ₗ⁅ℂ⁆ Matrix J J ℂ} {H : g}

private theorem isolate (h : R.Grading (L H) d) (X : g) (c : ℝ) (s : Finset ℝ) :
    ∃ Y : g, (∀ i j, d i - d j = c → R.block i j (L Y) = R.block i j (L X)) ∧
      ∀ i j, d i - d j ≠ c → d i - d j ∈ s → R.block i j (L Y) = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨X,fun _ _ _ ↦ rfl,fun _ _ _ hf ↦ (Finset.notMem_empty _ hf).elim⟩
  | @insert a s _ ih =>
    obtain ⟨Y,hy,hs⟩ := ih
    by_cases he : a = c
    · refine ⟨Y,hy,fun i j hn hm ↦ hs i j hn ?_⟩
      exact (Finset.mem_insert.mp hm).resolve_left (fun e ↦ hn (e.trans he))
    let Z := (((c:ℂ)-a)⁻¹) • (⁅H,Y⁆ - (a:ℂ) • Y)
    have hz (i j : ι) : R.block i j (L Z) =
        (((c:ℂ)-a)⁻¹ * (((d i - d j : ℝ):ℂ)-a)) • R.block i j (L Y) := by
      unfold Z
      rw [map_smul,map_sub,LieHom.map_lie,map_smul,
        map_smul,map_sub,h.bracket,map_smul,← sub_smul,smul_smul]
    refine ⟨Z,?_,?_⟩
    · intro i j hij
      have hn : (c:ℂ) - a ≠ 0 := sub_ne_zero.mpr (fun e ↦ he (Complex.ofReal_injective e.symm))
      rw [hz,hij,inv_mul_cancel₀ hn,one_smul,hy i j hij]
    intro i j hn hm
    rw [hz]
    rcases Finset.mem_insert.mp hm with ha|ha
    · rw [ha,sub_self,mul_zero,zero_smul]
    rw [hs i j hn ha,smul_zero]

/-- Every component of a matrix in the image, for a fixed difference
of grading weights, belongs to the same image. -/
theorem Grading.component (h : R.Grading (L H) d) (hl : Function.Injective L)
    (X : g) (c : ℝ) :
    ∃ Y : g, ⁅H,Y⁆ = (c:ℂ) • Y ∧ ∀ i j,
      R.block i j (L Y) = if d i - d j = c then R.block i j (L X) else 0 := by
  let s := Finset.univ.image (fun a : ι × ι ↦ d a.1 - d a.2)
  obtain ⟨Y,hy,hs⟩ := isolate h X c s
  have hb (i j : ι) :
      R.block i j (L Y) = if d i - d j = c then R.block i j (L X) else 0 := by
    split
    · exact hy i j ‹_›
    · exact hs i j ‹_› (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)
  refine ⟨Y,hl (R.ext_block ?_),hb⟩
  intro i j
  rw [LieHom.map_lie,map_smul,h.bracket,map_smul]
  by_cases he : d i - d j = c
  · rw [he]
  rw [hb,if_neg he,smul_zero,smul_zero]

theorem Grading.mem_sum (h : R.Grading (L H) d) (hl : Function.Injective L)
    (X : g) (p : ℝ → Prop)
    (hx : ∀ i j, ¬p (d i - d j) → R.block i j (L X) = 0) :
    X ∈ ⨆ c : {x : ℝ // p x}, (ad ℂ g H).eigenspace (c.val : ℂ) := by
  let s := (Finset.univ.image (fun a : ι × ι ↦ d a.1 - d a.2)).filter p
  choose Y he hy using h.component hl X
  have hh : X = ∑ c ∈ s, Y c := by
    apply hl
    apply R.ext_block
    intro i j
    rw [map_sum,map_sum]
    by_cases hp : p (d i - d j)
    · have hm : d i - d j ∈ s :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩,hp⟩
      rw [Finset.sum_eq_single_of_mem _ hm,hy,if_pos rfl]
      intro c _ hn
      rw [hy,if_neg (Ne.symm hn)]
    rw [hx i j hp,Finset.sum_eq_zero]
    intro c hc
    rw [hy,if_neg (show d i - d j ≠ c from fun e ↦ hp (e.symm ▸ (Finset.mem_filter.mp hc).2))]
  rw [hh]
  refine Submodule.sum_mem _ fun c hc ↦ Submodule.mem_iSup_of_mem
    (⟨c,(Finset.mem_filter.mp hc).2⟩ : {x : ℝ // p x}) ?_
  exact Module.End.mem_eigenspace_iff.mpr (he c)

end MatrixResolution
end ClassicalFPP
