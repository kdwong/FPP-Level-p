import ClassicalFPP.SplitAxisMultiplicities

/-! The determinant exponents of the actual paired and unpaired split directions. -/

noncomputable section
open Matrix
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

/-- The split diagonal function equal to one on a specified joint
eigenspace and zero on every other joint eigenspace. -/
def centralSplitBasis (q : Fin (n - s)) : centralSplitFunctions s hs :=
  (centralSplitFunctionEquiv s hs).symm ((Pi.basisFun ℝ (Fin (n - s))) q)

theorem centralSplitBasis_expansion (d : centralSplitFunctions s hs) :
    d = ∑ q, (centralSplitFunctionEquiv s hs d q) • centralSplitBasis s hs q := by
  apply (centralSplitFunctionEquiv s hs).injective
  rw [map_sum]
  simp only [map_smul, centralSplitBasis, LinearEquiv.apply_symm_apply]
  exact ((Pi.basisFun ℝ (Fin (n - s))).sum_repr (centralSplitFunctionEquiv s hs d)).symm

/-- The exponent of the absolute determinant on the joint positive
eigenspace. The continuous differential itself is unchanged. -/
def centralSplitDeterminantExponent (ν : centralSplitFunctions s hs →ₗ[ℝ] ℂ)
    (q : Fin (n - s)) : ℂ :=
  ν (centralSplitBasis s hs q) / (if q.val < s then 2 else 1)

theorem centralSplitDeterminantExponent_paired
    (ν : centralSplitFunctions s hs →ₗ[ℝ] ℂ) (q : Fin (n - s)) (hq : q.val < s) :
    centralSplitDeterminantExponent s hs ν q = ν (centralSplitBasis s hs q) / 2 := by
  simp only [centralSplitDeterminantExponent, if_pos hq]

theorem centralSplitDeterminantExponent_unpaired
    (ν : centralSplitFunctions s hs →ₗ[ℝ] ℂ) (q : Fin (n - s)) (hq : ¬q.val < s) :
    centralSplitDeterminantExponent s hs ν q = ν (centralSplitBasis s hs q) := by
  simp only [centralSplitDeterminantExponent, if_neg hq, div_one]

/-- Evaluation of the same actual continuous differential is the sum
of its determinant exponents times the traces on the actual positive
joint eigenspaces. In particular, a paired exponent is half the
differential on the scalar identity of its two-dimensional block. -/
theorem central_split_parameter_trace_expansion
    (ν : centralSplitFunctions s hs →ₗ[ℝ] ℂ) (d : centralSplitFunctions s hs) :
    ν d = ∑ q, centralSplitDeterminantExponent s hs ν q *
      (Matrix.trace (Matrix.diagonal
        (fun i : {i : Fin n // centralSplitAxis s hs i = q} ↦ d.val i.val)) : ℝ) := by
  calc
    ν d = ν (∑ q, (centralSplitFunctionEquiv s hs d q) • centralSplitBasis s hs q) :=
      congrArg ν (centralSplitBasis_expansion s hs d)
    _ = ∑ q, (centralSplitFunctionEquiv s hs d q) • ν (centralSplitBasis s hs q) := by
      simp only [map_sum, map_smul]
    _ = _ := by
      have hmap (x : ℝ) : algebraMap ℝ ℂ x = (x : ℂ) := rfl
      apply Finset.sum_congr rfl
      intro q _
      rw [centralSplitAxis_trace]
      change (d.val (centralSplitAxisRepresentative s q)) • ν (centralSplitBasis s hs q) = _
      simp only [centralSplitDeterminantExponent, Algebra.smul_def,
        hmap, Complex.ofReal_mul]
      split_ifs <;> push_cast <;> ring

end ClassicalFPP.SectionFour
