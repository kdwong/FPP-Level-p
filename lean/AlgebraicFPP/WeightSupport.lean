import AlgebraicFPP.WeightDegrees
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Basic

/-! Finite generation of the group of degrees. -/
noncomputable section
open Module
namespace ClassicalFPP.WeightLattice
set_option autoImplicit false
set_option maxHeartbeats 420000

variable {A : Type*} [CommRing A] [Algebra ℂ A] (T : Derivation ℂ A A)
  (W : Submodule ℤ ℂ)

private def homogeneousSpan : Submodule ℂ A :=
  ⨆ a : W, Module.End.maxGenEigenspace T.toLinearMap (a : ℂ)

private theorem homogeneousSpan_mul {x y : A}
    (hx : x ∈ homogeneousSpan T W) (hy : y ∈ homogeneousSpan T W) :
    x*y ∈ homogeneousSpan T W := by
  unfold homogeneousSpan at hx hy
  induction hx using Submodule.iSup_induction' with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [add_mul]; exact Submodule.add_mem _ hu hv
  | mem a u hu =>
    induction hy using Submodule.iSup_induction' with
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add v w _ _ hv hw => rw [mul_add]; exact Submodule.add_mem _ hv hw
    | mem b v hv =>
      exact Submodule.mem_iSup_of_mem (a+b) (RationalComodule.product_mem_tangentGenEigenspace T _ _ hu hv)

/-- A locally finite derivation of a finitely generated algebra has all its
degrees in a finitely generated additive subgroup. -/
theorem exists_support [Algebra.FiniteType ℂ A]
    (hT : (⨆ a : ℂ, Module.End.maxGenEigenspace T.toLinearMap a) = ⊤) :
    ∃ U : Submodule ℤ ℂ, U.FG ∧ Supported T U := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℂ) (A := A)
  have hfg : (Submodule.span ℂ (s : Set A)).FG := Submodule.fg_span s.finite_toSet
  obtain ⟨t, ht⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup (Submodule ℂ A)
    ((Submodule.fg_iff_compact _).mp hfg)
    (fun a : ℂ ↦ Module.End.maxGenEigenspace T.toLinearMap a) (by rw [hT]; exact le_top)
  let U := Submodule.span ℤ (t : Set ℂ)
  have hle : Submodule.span ℂ (s : Set A) ≤ homogeneousSpan T U := by
    refine ht.trans (iSup₂_le fun a ha ↦ ?_)
    exact le_iSup (fun b : U ↦ Module.End.maxGenEigenspace T.toLinearMap (b : ℂ))
      (⟨a,Submodule.subset_span ha⟩ : U)
  refine ⟨U, Submodule.fg_span t.finite_toSet, top_unique ?_⟩
  intro x htop
  clear htop
  change x ∈ homogeneousSpan T U
  have hx : x ∈ Algebra.adjoin ℂ (s : Set A) := by rw [hs]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact hle (Submodule.subset_span hy)
  | algebraMap r =>
    apply Submodule.mem_iSup_of_mem (0 : U)
    apply End.eigenspace_le_maxGenEigenspace
    rw [End.mem_eigenspace_iff]
    change T (algebraMap ℂ A r) = (0 : ℂ) • _
    simp
  | add _ _ _ _ hi hj => exact Submodule.add_mem _ hi hj
  | mul _ _ _ _ hi hj => exact homogeneousSpan_mul T U hi hj

/-- Every eigenvalue belongs to any group supporting the grading. -/
theorem Supported.mem (h : Supported T W) {a : ℂ} {x : A} (hx : x ≠ 0)
    (he : T x = a • x) : a ∈ W := by
  by_contra ha
  have hv : x ∈ Module.End.maxGenEigenspace T.toLinearMap a :=
    End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.mpr he)
  have hl : (⨆ b : W, Module.End.maxGenEigenspace T.toLinearMap (b : ℂ)) ≤
      ⨆ b : ℂ, ⨆ _ : b ≠ a, Module.End.maxGenEigenspace T.toLinearMap b := by
    refine iSup_le fun b ↦ le_iSup_of_le (b : ℂ) (le_iSup_of_le ?_ le_rfl)
    intro hb
    exact ha (hb ▸ b.property)
  have hm : x ∈ ⨆ b : W, Module.End.maxGenEigenspace T.toLinearMap (b : ℂ) := h.symm ▸ Submodule.mem_top
  exact hx (Submodule.disjoint_def.mp
    ((iSupIndep_def.mp (Module.End.independent_maxGenEigenspace T.toLinearMap)) a) x hv (hl hm))

end ClassicalFPP.WeightLattice
