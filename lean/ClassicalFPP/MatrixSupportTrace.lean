import SharedGK.Modules.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Lie.OfAssociative

/-! The adjoint trace of a matrix algebra with prescribed support. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 2500
namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
variable {L I : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [DecidableEq I] [Fintype I]

/-- A faithful matrix representation whose image consists of all the
matrices supported on a relation has adjoint trace equal to the sum
of the corresponding diagonal differences. -/
theorem trace_ad_of_matrix_support
    (φ : L →ₗ⁅ℂ⁆ Matrix I I ℂ) (hφ : Function.Injective φ)
    (r : I → I → Prop) [DecidableRel r]
    (hs : ∀ y i j, ¬r i j → φ y i j = 0)
    (hu : ∀ i j, r i j → ∃ y, φ y = Matrix.single i j 1) (x : L) :
    LinearMap.trace ℂ L (LieAlgebra.ad ℂ L x) =
      ∑ i, ∑ j, if r i j then φ x i i - φ x j j else 0 := by
  have h : ∀ i j, ∃ y, φ y = if r i j then Matrix.single i j 1 else 0 := by
    intro i j
    by_cases hij : r i j
    · rw [if_pos hij]
      exact hu i j hij
    · exact ⟨0,by rw [map_zero,if_neg hij]⟩
  choose e he using h
  let f (i j : I) : Module.Dual ℂ L :=
    { toFun := fun y ↦ φ y i j
      map_add' := by intro u v; rw [map_add]; rfl
      map_smul' := by intro c v; rw [map_smul]; rfl }
  have expansion (y : L) : ∑ i, ∑ j, f i j y • e i j = y := by
    apply hφ
    simp only [map_sum,map_smul]
    refine Eq.trans ?_ (Matrix.matrix_eq_sum_single (φ y)).symm
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change φ y i j • φ (e i j) = _
    rw [he]
    by_cases hij : r i j
    · rw [if_pos hij,Matrix.smul_single,smul_eq_mul,mul_one]
    · rw [if_neg hij,hs y i j hij,smul_zero,Matrix.single_zero]
  let T := LieAlgebra.ad ℂ L x
  have ht : T = ∑ i, ∑ j, (f i j).smulRight (T (e i j)) := by
    apply LinearMap.ext
    intro y
    exact (congrArg T (expansion y)).symm.trans (by
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smulRight_apply])
  change LinearMap.trace ℂ L T = _
  rw [ht]
  simp only [map_sum,LinearMap.trace_smulRight]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change φ ⁅x,e i j⁆ i j = _
  rw [φ.map_lie,he]
  by_cases hij : r i j
  · rw [if_pos hij,if_pos hij]
    change (φ x * Matrix.single i j (1 : ℂ) - Matrix.single i j (1 : ℂ) * φ x : Matrix I I ℂ) i j = _
    simp
  · rw [if_neg hij,if_neg hij,lie_zero]
    rfl

end ClassicalFPP
