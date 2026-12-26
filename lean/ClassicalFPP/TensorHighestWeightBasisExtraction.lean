import ClassicalFPP.TensorEnvelopingCentralPolynomial
import Mathlib.LinearAlgebra.TensorProduct.Basis
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootTriangularDecomposition

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g E V I : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]

/-- In a tensor with a Cartan eigenbasis in the first factor, a highest
vector has a nonzero coefficient which is highest in the second
factor. Choose a nonzero coefficient with minimal real first-factor
weight on the regular element defining the positive roots. -/
theorem exists_highestWeight_tensor_coefficient_of_basis
    (h : LieSubalgebra ℂ g) [LieRing.IsNilpotent h] (H₀ : h)
    (hroot : ∀ (α : Module.Dual ℂ h) (x : g), x ∈ rootSpace h (α : h → ℂ) →
      ⁅(H₀ : g), x⁆ = α H₀ • x)
    (d : g →ₗ⁅ℂ⁆ Module.End ℂ E) (c : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (b : Module.Basis I ℂ E) (β : I → Module.Dual ℂ h)
    (hb : ∀ i (H : h), d (H : g) (b i) = β i H • b i)
    (η : Module.Dual ℂ h) (t : E ⊗[ℂ] V) (ht : t ≠ 0)
    (hη : ∀ H : h, diagonalTensorLieAction d c (H : g) t = η H • t)
    (hpos : ∀ X : positiveRootSubalgebra h H₀, diagonalTensorLieAction d c (X : g) t = 0) :
    ∃ (i : I) (v : V), v ≠ 0 ∧
      (∀ H : h, c (H : g) v = (η - β i) H • v) ∧
      ∀ X : positiveRootSubalgebra h H₀, c (X : g) v = 0 := by
  classical
  let K := TensorProduct.equivFinsuppOfBasisLeft (N := V) b
  let f := K t
  have hf : f ≠ 0 := fun hz ↦ ht (K.injective (hz.trans K.map_zero.symm))
  have hs : f.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun he ↦ hf (Finsupp.support_eq_empty.mp he))
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image f.support (fun j ↦ (β j H₀).re) hs
  let P₀ : E ⊗[ℂ] V →ₗ[ℂ] V := (Finsupp.lapply i).comp K.toLinearMap
  have htmul (e : E) (v : V) : P₀ (e ⊗ₜ[ℂ] v) = b.repr e i • v :=
    TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply b e v i
  have hcoord (H : h) (e : E) : b.repr (d (H : g) e) i = β i H • b.repr e i := by
    let A := (b.coord i).comp (d (H : g))
    let B := β i H • b.coord i
    have he : A = B := by
      apply b.ext
      intro j
      change b.repr (d (H : g) (b j)) i = β i H • b.repr (b j) i
      rw [hb, map_smul, Finsupp.smul_apply, b.repr_self_apply]
      by_cases hji : j = i
      · subst j
        rfl
      · simp only [hji, if_false, smul_zero]
    exact LinearMap.congr_fun he e
  have hrep : ∑ j ∈ f.support, b j ⊗ₜ[ℂ] f j = t := by
    change f.sum (fun j v ↦ b j ⊗ₜ[ℂ] v) = t
    rw [← TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
    exact K.symm_apply_apply t
  refine ⟨i, f i, Finsupp.mem_support_iff.mp hi, ?_, ?_⟩
  · intro H
    have hd (x : E ⊗[ℂ] V) :
        P₀ (diagonalTensorLieAction d c (H : g) x) =
          β i H • P₀ x + c (H : g) (P₀ x) := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, smul_add]; abel
      | tmul e w =>
        rw [diagonalTensorLieAction_tmul, map_add, htmul, htmul, htmul, hcoord, smul_smul,
          map_smul, smul_eq_mul]
    have he := congrArg P₀ (hη H)
    rw [hd, map_smul] at he
    change β i H • f i + c (H : g) (f i) = η H • f i at he
    rw [LinearMap.sub_apply, sub_smul, ← he, add_sub_cancel_left]
  · have hroot (α : Module.Dual ℂ h) (ha : 0 < (α H₀).re)
        (x : g) (hx : x ∈ rootSpace h (α : h → ℂ)) : c x (f i) = 0 := by
      have hX : x ∈ positiveRootSubalgebra h H₀ :=
        LieSubmodule.mem_iSup_of_mem α (LieSubmodule.mem_iSup_of_mem ha hx)
      have hbr : ⁅(H₀ : g), x⁆ = α H₀ • x :=
        hroot α x hx
      have hzero (j : I) (hj : j ∈ f.support) : b.repr (d x (b j)) i = 0 := by
        have he := LinearMap.congr_fun (d.map_lie (H₀ : g) x) (b j)
        change d ⁅(H₀ : g), x⁆ (b j) =
          d (H₀ : g) (d x (b j)) - d x (d (H₀ : g) (b j)) at he
        rw [hbr, map_smul, LinearMap.smul_apply, hb, map_smul] at he
        have he' : d (H₀ : g) (d x (b j)) = (α H₀ + β j H₀) • d x (b j) := by
          rw [add_smul, he, sub_add_cancel]
        have h := congrArg (fun e : E ↦ b.repr e i) he'
        rw [hcoord, map_smul, Finsupp.smul_apply] at h
        have hneq : β i H₀ - (α H₀ + β j H₀) ≠ 0 := by
          intro hf₀
          have hf₁ := congrArg Complex.re (sub_eq_zero.mp hf₀)
          rw [Complex.add_re] at hf₁
          linarith [hmin j hj]
        exact (smul_eq_zero.mp (show (β i H₀ - (α H₀ + β j H₀)) • b.repr (d x (b j)) i = 0
          by rw [sub_smul, h, sub_self])).resolve_left hneq
      have hh : P₀ (diagonalTensorLieAction d c x t) = c x (f i) := by
        rw [← hrep, map_sum, map_sum]
        calc
          _ = ∑ j ∈ f.support, b.repr (b j) i • c x (f j) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [diagonalTensorLieAction_tmul, map_add, htmul, htmul, hzero j hj, zero_smul, zero_add]
          _ = _ := by
            rw [Finset.sum_eq_single_of_mem i hi]
            · simp
            · intro j _ hji
              simp [Module.Basis.repr_self_apply, hji]
      exact hh.symm.trans (by rw [hpos ⟨x, hX⟩, map_zero])
    have hl : (positiveRootSubalgebra h H₀).toSubmodule ≤ (c.toLinearMap.flip (f i)).ker := by
      rw [show (positiveRootSubalgebra h H₀).toSubmodule =
          ⨆ α : Module.Dual ℂ h, ⨆ (_ : 0 < (α H₀).re), (rootSpace h (α : h → ℂ)).toSubmodule
        from by simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]]
      exact iSup₂_le (fun α hα x hx ↦ hroot α hα x hx)
    exact fun x ↦ hl x.property

end ClassicalFPP

