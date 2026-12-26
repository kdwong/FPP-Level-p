import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootTriangularDecomposition
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ClassicalFPP.SectionSixCoefficientVectors

/-! Positive compact roots in an arbitrary weight basis. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V : Type} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  {H : LieSubalgebra ℂ L} [LieRing.IsNilpotent H] {H₀ : H}
  {Γ : L →ₗ⁅ℂ⁆ Module.End ℂ V}

variable {ι : Type} {b : Basis ι ℂ V} {d : ι → ℂ}

/-- Generalized root spaces suffice. A matrix entry of a root vector
can be nonzero only when the two eigenvalues differ by its root. -/
theorem positive_coefficient
    (h : ∀ i, Γ H₀.val (b i) = d i • b i)
    (Y : positiveRootSubalgebra H H₀) {i j : ι} (hd : (d j).re ≤ (d i).re) :
    b.coord j (Γ Y.val (b i)) = 0 := by
  let c : Dual ℂ L := (b.coord j).comp
    ((LinearMap.applyₗ (R := ℂ) (b i)).comp Γ.toLinearMap)
  suffices hs : (positiveRootSubalgebra H H₀).toSubmodule ≤ LinearMap.ker c from hs Y.property
  change (⨆ a : Dual ℂ H, ⨆ (_ : 0 < (a H₀).re), rootSpace H (a : H → ℂ)).toSubmodule ≤ _
  simp only [LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun a ↦ iSup_le fun ha ↦ ?_
  intro y hy
  let A := LieModule.toEnd ℂ H L H₀ - a H₀ • 1
  let z := d j - d i - a H₀
  have hz : z ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp only [z, Complex.sub_re, Complex.zero_re] at hr
    linarith
  have hc (x : L) : c (A x) = z * c x := by
    change b.coord j (Γ (⁅H₀.val, x⁆ - a H₀ • x) (b i)) = z * b.coord j (Γ x (b i))
    rw [map_sub, Γ.map_lie, map_smul, LieRing.of_associative_ring_bracket,
      LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
      Module.End.mul_apply, map_sub, map_sub, diagonal_coordinate b _ d h, h, map_smul,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    unfold z
    ring
  obtain ⟨n, hn⟩ := (LieModule.mem_genWeightSpace L (a : H → ℂ) y).mp hy H₀
  change (A ^ n) y = 0 at hn
  have hpow (m : ℕ) : c ((A ^ m) y) = z ^ m * c y := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, hc, ih, pow_succ', mul_assoc]
  have he := hpow n
  rw [hn, map_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hz)

/-- A triangularity criterion allowing one additional vanishing
entry, as occurs for paired isotropic axes in the orthogonal group. -/
theorem positive_in_span [Fintype ι]
    (h : ∀ i, Γ H₀.val (b i) = d i • b i)
    (Y : positiveRootSubalgebra H H₀) (i : ι) (S : Set V)
    (hs : ∀ j, (d i).re < (d j).re → b.coord j (Γ Y.val (b i)) ≠ 0 → b j ∈ S) :
    Γ Y.val (b i) ∈ Submodule.span ℂ S := by
  rw [← b.sum_repr (Γ Y.val (b i))]
  apply Submodule.sum_mem
  intro j _
  by_cases hn : b.coord j (Γ Y.val (b i)) = 0
  · rw [Basis.coord_apply] at hn
    rw [hn, zero_smul]
    exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    (hs j (lt_of_not_ge (fun he ↦ hn (positive_coefficient h Y he))) hn))

end ClassicalFPP.SectionSix
