import ClassicalFPP.MatrixParabolic

/-! Projection of a parabolic onto the centralizer of a coarser grading. -/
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

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A linear map vanishing on brackets with $S$ depends only on
the entries between equal eigenspaces of $S$. -/
theorem Grading.vanishes (h : R.Grading (L H) d) (hl : Function.Injective L)
    (F : g →ₗ[ℂ] V) (hf : ∀ X, F ⁅H,X⁆ = 0)
    (Y : g) (hy : ∀ i j, d i = d j → R.block i j (L Y) = 0) : F Y = 0 := by
  have he : Y ∈ ⨆ c : {x : ℝ // x ≠ 0}, (ad ℂ g H).eigenspace (c.val:ℂ) := by
    refine h.mem_sum hl Y (fun x ↦ x ≠ 0) (fun i j hn ↦ hy i j ?_)
    exact sub_eq_zero.mp (not_not.mp hn)
  clear hy
  induction he using Submodule.iSup_induction' with
  | zero => exact map_zero F
  | add X Y _ _ hx hy => rw [map_add,hx,hy,add_zero]
  | mem c X hx =>
    have hx' : ⁅H,X⁆ = (c.val:ℂ) • X := Module.End.mem_eigenspace_iff.mp hx
    have hz := hf X
    rw [hx',map_smul] at hz
    exact (smul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr c.property)

/-- Suppose the differences of the $D$-weights on the nonnegative
$H$-blocks of degree zero for $S$ belong to $\{0,2\}$. Then every
linear image which kills brackets with $S$ satisfies the quadratic
relation for the action of $D$ on the parabolic. -/
theorem Grading.quadratic {S D : g} {s u : ι → ℝ} (h : R.Grading (L H) d)
    (hs : R.Grading (L S) s) (hu : R.Grading (L D) u) (hl : Function.Injective L)
    (hd : ∀ i j, d j ≤ d i → s i = s j → u i - u j = 0 ∨ u i - u j = 2)
    (F : g →ₗ[ℂ] V) (hf : ∀ X, F ⁅S,X⁆ = 0)
    (Y : g) (hy : Y ∈ nonnegativeAdjointSubalgebra H) :
    F ⁅D,⁅D,Y⁆⁆ = (2:ℂ) • F ⁅D,Y⁆ := by
  rw [← map_smul,← sub_eq_zero,← map_sub]
  apply hs.vanishes hl F hf
  intro i j hij
  simp only [map_sub,LieHom.map_lie,map_smul,hu.bracket]
  rcases lt_or_ge (d i) (d j) with he|he
  · simp only [h.upper hy i j he,smul_zero,sub_self]
  rcases hd i j he hij with hw|hw
  · simp only [hw,Complex.ofReal_zero,zero_smul,smul_zero,sub_self]
  rw [hw,show ((2:ℝ):ℂ) = 2 by norm_num,sub_self]

end MatrixResolution
end ClassicalFPP
