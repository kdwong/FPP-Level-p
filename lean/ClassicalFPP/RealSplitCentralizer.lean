import ClassicalFPP.SectionFourCentralSplitDimension

/-! A single regular element determines the full centralizer of the real split subspace. -/

noncomputable section
open Matrix LieAlgebra
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

/-- A positive diagonal coefficient on each distinct paired or unpaired axis. -/
def centralRegularSplitCoefficient (i : Fin n) : ℝ :=
  ((n - s : ℕ) : ℝ) - ((centralSplitAxis s hs i).val : ℝ)

theorem centralRegularSplitCoefficient_pos (i : Fin n) :
    0 < centralRegularSplitCoefficient s hs i := by
  dsimp [centralRegularSplitCoefficient]
  exact sub_pos.mpr (by exact_mod_cast (centralSplitAxis s hs i).isLt)

theorem centralRegularSplitCoefficient_paired (i : Fin n) :
    centralRegularSplitCoefficient s hs (centralPairedAxes s hs i) =
      centralRegularSplitCoefficient s hs i := by
  simp only [centralRegularSplitCoefficient, centralSplitAxis_paired]

theorem centralRegularSplitCoefficient_eq_iff (i j : Fin n) :
    centralRegularSplitCoefficient s hs i = centralRegularSplitCoefficient s hs j ↔
      centralSplitAxis s hs i = centralSplitAxis s hs j := by
  constructor
  · intro h
    apply Fin.ext
    have he : ((centralSplitAxis s hs i).val : ℝ) = ((centralSplitAxis s hs j).val : ℝ) := by
      dsimp [centralRegularSplitCoefficient] at h
      linarith
    exact_mod_cast he
  · intro h
    simp only [centralRegularSplitCoefficient, h]

theorem centralSplitFunction_eq_of_axis_eq (d : centralSplitFunctions s hs) (i j : Fin n)
    (h : centralSplitAxis s hs i = centralSplitAxis s hs j) : d.val i = d.val j := by
  have he := congrArg Subtype.val ((centralSplitFunctionEquiv s hs).symm_apply_apply d)
  have hi := congrFun he i
  have hj := congrFun he j
  change centralSplitFunctionEquiv s hs d (centralSplitAxis s hs i) = d.val i at hi
  change centralSplitFunctionEquiv s hs d (centralSplitAxis s hs j) = d.val j at hj
  exact hi.symm.trans ((congrArg (centralSplitFunctionEquiv s hs d) h).trans hj)

/-- The regular split element, before the common real symplectic change of basis. -/
def centralRegularSplitWeights : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (centralRegularSplitCoefficient s hs) (fun i ↦ -centralRegularSplitCoefficient s hs i)

theorem centralRegularSplitWeights_equal (d : centralSplitFunctions s hs)
    (i j : Fin n ⊕ Fin n)
    (h : centralRegularSplitWeights s hs i = centralRegularSplitWeights s hs j) :
    Sum.elim d.val (fun k ↦ -d.val k) i = Sum.elim d.val (fun k ↦ -d.val k) j := by
  rcases i with i | i <;> rcases j with j | j
  · exact centralSplitFunction_eq_of_axis_eq s hs d i j
      ((centralRegularSplitCoefficient_eq_iff s hs i j).mp h)
  · have hi := centralRegularSplitCoefficient_pos s hs i
    have hj := centralRegularSplitCoefficient_pos s hs j
    change centralRegularSplitCoefficient s hs i = -centralRegularSplitCoefficient s hs j at h
    linarith
  · have hi := centralRegularSplitCoefficient_pos s hs i
    have hj := centralRegularSplitCoefficient_pos s hs j
    change -centralRegularSplitCoefficient s hs i = centralRegularSplitCoefficient s hs j at h
    linarith
  · change -d.val i = -d.val j
    have hc : centralRegularSplitCoefficient s hs i = centralRegularSplitCoefficient s hs j :=
      neg_injective h
    exact congrArg Neg.neg (centralSplitFunction_eq_of_axis_eq s hs d i j
      ((centralRegularSplitCoefficient_eq_iff s hs i j).mp hc))

/-- The full real matrix centralizer of the split subspace is already
the centralizer of its specified regular element. The same assertion
therefore holds after restriction to the actual symplectic group. -/
theorem central_split_centralizer_regular (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    X * Matrix.diagonal (centralRegularSplitWeights s hs) =
      Matrix.diagonal (centralRegularSplitWeights s hs) * X ↔
    ∀ d : centralSplitFunctions s hs,
      X * Matrix.diagonal (Sum.elim d.val (fun i ↦ -d.val i)) =
        Matrix.diagonal (Sum.elim d.val (fun i ↦ -d.val i)) * X := by
  constructor
  · intro h d
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have he := congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦ M i j) h
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    by_cases hij : centralRegularSplitWeights s hs i = centralRegularSplitWeights s hs j
    · rw [centralRegularSplitWeights_equal s hs d i j hij]
      exact mul_comm _ _
    · have hz : (centralRegularSplitWeights s hs i - centralRegularSplitWeights s hs j) * X i j = 0 := by
        nlinarith [he]
      have hx : X i j = 0 := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hij)
      simp only [hx, zero_mul, mul_zero]
  · intro h
    exact h ⟨centralRegularSplitCoefficient s hs, centralRegularSplitCoefficient_paired s hs⟩

end ClassicalFPP.SectionFour
