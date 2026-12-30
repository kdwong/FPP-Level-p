import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-! An upper bound on the eigenvalues of the sum of two tensor-factor actions. -/

noncomputable section
open scoped TensorProduct

namespace ClassicalFPP

/-- The tensor sum is spanned by eigenvectors whose eigenvalues have
real parts at most the sum of the two bounds. -/
theorem tensor_sum_bounded_eigenspaces_eq_top
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A : Module.End ℂ V) (B : Module.End ℂ W) (a b : ℝ)
    (hA : (⨆ c : ℂ, A.eigenspace c) = ⊤)
    (hB : (⨆ c : ℂ, B.eigenspace c) = ⊤)
    (hAbound : ∀ (c : ℂ) (v : V), v ≠ 0 → A v = c • v → c.re ≤ a)
    (hBbound : ∀ (c : ℂ) (w : W), w ≠ 0 → B w = c • w → c.re ≤ b) :
    (⨆ d : ℂ, ⨆ (_ : d.re ≤ a + b),
      Module.End.eigenspace (A.rTensor W + B.lTensor V) d) = ⊤ := by
  classical
  let T : Module.End ℂ (V ⊗[ℂ] W) := A.rTensor W + B.lTensor V
  let S := ⨆ d : ℂ, ⨆ (_ : d.re ≤ a + b), T.eigenspace d
  have htmul (v : V) (w : W) : v ⊗ₜ[ℂ] w ∈ S := by
    have hv : v ∈ ⨆ d : ℂ, A.eigenspace d := hA ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | zero => simp only [TensorProduct.zero_tmul]; exact S.zero_mem
    | add v v' _ _ hv hv' => rw [TensorProduct.add_tmul]; exact S.add_mem hv hv'
    | mem d v hv =>
      have hw : w ∈ ⨆ e : ℂ, B.eigenspace e := hB ▸ Submodule.mem_top
      induction hw using Submodule.iSup_induction' with
      | zero => simp only [TensorProduct.tmul_zero]; exact S.zero_mem
      | add w w' _ _ hw hw' => rw [TensorProduct.tmul_add]; exact S.add_mem hw hw'
      | mem e w hw =>
        by_cases hv0 : v = 0
        · simp only [hv0, TensorProduct.zero_tmul]; exact S.zero_mem
        by_cases hw0 : w = 0
        · simp only [hw0, TensorProduct.tmul_zero]; exact S.zero_mem
        have hav := Module.End.mem_eigenspace_iff.mp hv
        have hbw := Module.End.mem_eigenspace_iff.mp hw
        have hde : (d + e).re ≤ a + b := by
          rw [Complex.add_re]
          exact add_le_add (hAbound d v hv0 hav) (hBbound e w hw0 hbw)
        apply Submodule.mem_iSup_of_mem (d + e)
        apply Submodule.mem_iSup_of_mem hde
        apply Module.End.mem_eigenspace_iff.mpr
        change T (v ⊗ₜ[ℂ] w) = (d + e) • (v ⊗ₜ[ℂ] w)
        simp only [T, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
          hav, hbw, TensorProduct.smul_tmul', TensorProduct.tmul_smul, add_smul]
  have htop : S = ⊤ := by
    apply top_unique
    intro z _
    induction z using TensorProduct.induction_on with
    | zero => exact S.zero_mem
    | tmul v w => exact htmul v w
    | add z z' hz hz' => exact S.add_mem (hz Submodule.mem_top) (hz' Submodule.mem_top)
  exact htop

/-- If two complex endomorphisms have spanning eigenspaces and eigenvalues
with real parts bounded by `a` and `b`, respectively, their sum on the tensor
product has every eigenvalue bounded in real part by `a+b`. -/
theorem tensor_sum_eigenvalue_realPart_le
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A : Module.End ℂ V) (B : Module.End ℂ W) (a b : ℝ)
    (hA : (⨆ c : ℂ, A.eigenspace c) = ⊤)
    (hB : (⨆ c : ℂ, B.eigenspace c) = ⊤)
    (hAbound : ∀ (c : ℂ) (v : V), v ≠ 0 → A v = c • v → c.re ≤ a)
    (hBbound : ∀ (c : ℂ) (w : W), w ≠ 0 → B w = c • w → c.re ≤ b)
    (c : ℂ) (u : V ⊗[ℂ] W) (hu : u ≠ 0)
    (hcu : (A.rTensor W + B.lTensor V) u = c • u) : c.re ≤ a + b := by
  let T : Module.End ℂ (V ⊗[ℂ] W) := A.rTensor W + B.lTensor V
  let S := ⨆ d : ℂ, ⨆ (_ : d.re ≤ a + b), T.eigenspace d
  have htop : S = ⊤ :=
    tensor_sum_bounded_eigenspaces_eq_top A B a b hA hB hAbound hBbound
  by_contra hnot
  have hd : Disjoint (T.eigenspace c) S :=
    T.eigenspaces_iSupIndep.disjoint_biSup (show ¬ c.re ≤ a + b from hnot)
  exact hu (Submodule.disjoint_def.mp hd u
    (Module.End.mem_eigenspace_iff.mpr hcu) (htop ▸ Submodule.mem_top))

end ClassicalFPP
