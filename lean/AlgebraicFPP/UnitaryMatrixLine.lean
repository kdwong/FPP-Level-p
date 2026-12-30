import ClassicalFPP.SectionFourGeneralLinearConnected
import ClassicalFPP.SectionFourUnitaryCompactEvaluation
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Idempotents on affine lines in the two general linear factors. -/
noncomputable section
open Matrix Polynomial Topology WithConv
open scoped Classical Matrix.Norms.Operator TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace SectionFour
open private generalLinearLine generalLinearLineDet generalLinearLineDet_eval from ClassicalFPP.SectionFourGeneralLinearConnected

variable {p q : ℕ}

/-- A regular function taking idempotent values along the invertible part
of the affine line from the identity to a pair of matrices has equal endpoint values. -/
theorem unitary_line_constant (g : UnitaryCompactMatrixGroup p q)
    (f : UnitaryCompactMatrixGroup p q → ℂ) (hf : Continuous f)
    (h : ∀ (z : ℂ) (u : UnitaryCompactMatrixGroup p q),
      u.1.val = 1 + z • (g.1.val - 1) → u.2.val = 1 + z • (g.2.val - 1) →
      f u * f u = f u) : f g = f 1 := by
  let P := generalLinearLineDet p g.1 * generalLinearLineDet q g.2
  have hp (z : ℂ) : P.eval z =
      (1 + z • (g.1.val - 1)).det * (1 + z • (g.2.val - 1)).det := by
    simp only [P, Polynomial.eval_mul, generalLinearLineDet_eval, generalLinearLine]
  let S := {z : ℂ | ¬ P.IsRoot z}
  have h0 : (0 : ℂ) ∈ S := by
    change P.eval 0 ≠ 0
    simp [hp]
  have h1 : (1 : ℂ) ∈ S := by
    change P.eval 1 ≠ 0
    simpa [hp] using mul_ne_zero g.1.det_ne_zero g.2.det_ne_zero
  have hn : P ≠ 0 := by
    intro he
    apply h0
    change P.eval 0 = 0
    rw [he, Polynomial.eval_zero]
  have hS : IsPathConnected S := by
    apply (Polynomial.finite_setOfPred_isRoot hn).countable.isPathConnected_compl_of_one_lt_rank
    rw [Complex.rank_real_complex]
    norm_num
  letI : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.mp hS
  have hu (z : S) :
      (1 + z.val • (g.1.val - 1)).det ≠ 0 ∧ (1 + z.val • (g.2.val - 1)).det ≠ 0 := by
    have hz : P.eval z.val ≠ 0 := z.property
    rw [hp] at hz
    exact mul_ne_zero_iff.mp hz
  let L : S → UnitaryCompactMatrixGroup p q := fun z ↦
    (Matrix.GeneralLinearGroup.mk'' (1 + z.val • (g.1.val - 1))
      (isUnit_iff_ne_zero.mpr (hu z).1),
     Matrix.GeneralLinearGroup.mk'' (1 + z.val • (g.2.val - 1))
      (isUnit_iff_ne_zero.mpr (hu z).2))
  have hc : Continuous L := by
    apply Continuous.prodMk
    · apply Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
      change Continuous (fun z : S ↦ 1 + z.val • (g.1.val - 1))
      fun_prop
    · apply Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
      change Continuous (fun z : S ↦ 1 + z.val • (g.2.val - 1))
      fun_prop
  have hsub : Set.range (f ∘ L) ⊆ ({0, 1} : Set ℂ) := by
    rintro _ ⟨z,rfl⟩
    have hm : f (L z) * (f (L z) - 1) = 0 := by
      rw [mul_sub,mul_one,h z.val (L z) rfl rfl,sub_self]
    exact (mul_eq_zero.mp hm).imp_right sub_eq_zero.mp
  have ht : (Set.range (f ∘ L)).Subsingleton :=
    (isPreconnected_range (hf.comp hc)).isDiscrete_iff_subsingleton.mp
      ((Set.finite_singleton (1 : ℂ)).insert 0 |>.subset hsub).isDiscrete
  have he : L ⟨1,h1⟩ = g := by
    apply Prod.ext <;> apply Units.ext
    · change 1 + (1 : ℂ) • (g.1.val - 1) = g.1.val
      simp
    · change 1 + (1 : ℂ) • (g.2.val - 1) = g.2.val
      simp
  have he' : L ⟨0,h0⟩ = 1 := by
    apply Prod.ext <;> apply Units.ext
    · change 1 + (0 : ℂ) • (g.1.val - 1) = 1
      simp
    · change 1 + (0 : ℂ) • (g.2.val - 1) = 1
      simp
  exact ht ⟨⟨1,h1⟩,congrArg f he⟩ ⟨⟨0,h0⟩,congrArg f he'⟩

theorem unitaryCompactMatrixPoint_continuous {A : Type} [CommRing A] [HopfAlgebra ℝ A]
    (C : UnitaryCompactCoordinates A p q) (a : ℂ ⊗[ℝ] A) :
    Continuous (fun g ↦ unitaryCompactMatrixPoint C g a) := by
  change Continuous (fun g : UnitaryCompactMatrixGroup p q ↦
    Algebra.TensorProduct.lift (generalLinearComplexPoint p g.1).ofConv
      (generalLinearComplexPoint q g.2).ofConv (fun _ _ ↦ Commute.all _ _) (C.coordinate a))
  induction C.coordinate a using TensorProduct.induction_on with
  | zero => simp only [map_zero]; exact continuous_const
  | add a b ha hb => simp only [map_add]; exact ha.add hb
  | tmul a b =>
    simp only [Algebra.TensorProduct.lift_tmul]
    exact ((generalLinearComplexPoint_contMDiff p a).continuous.comp continuous_fst).mul
      ((generalLinearComplexPoint_contMDiff q b).continuous.comp continuous_snd)

end SectionFour

end ClassicalFPP
