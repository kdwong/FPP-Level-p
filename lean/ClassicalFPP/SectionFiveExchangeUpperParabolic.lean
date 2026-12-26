import ClassicalFPP.MatrixSupportedLie
import ClassicalFPP.SectionFiveExchangeParabolicDecomposition
import ClassicalFPP.SectionFiveExchangeCasimirTrace

/-! The specified upper parabolic and its noncompact decomposition.

The parabolic and its nilpotent radical use the existing matrix-supported
Lie subalgebras. The one-line scalar assertion is quoted from the preceding
symplectic self-adjoint calculation. Draft awaiting its first examination.
-/

noncomputable section
open LieAlgebra LieModule Matrix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 200000

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

local notation "Mat" => exchangeMatrix (Fin 2)
local notation "p" => exchangeNoncompact (Fin 2)
local notation "Line" => Fin 1 ⊕ Fin 1

/-- The quaternionic plane containing an original complex coordinate. -/
def exchangePlane : ExchangeIndex → Fin 2 := Sum.elim id id

/-- Inclusion of the two complex coordinates of the specified plane. -/
def exchangePlaneIndex (i : Fin 2) : Line → ExchangeIndex :=
  Sum.elim (fun _ ↦ .inl i) (fun _ ↦ .inr i)

/-- The full two-dimensional complex block on a quaternionic plane. -/
def exchangePlaneMatrix (i : Fin 2) (Y : Mat) : Matrix Line Line ℂ :=
  Y.submatrix (exchangePlaneIndex i) (exchangePlaneIndex i)

/-- The upper parabolic preserving the first quaternionic line. -/
def exchangeUpperParabolic : LieSubalgebra ℂ Mat :=
  matrixSupportedLie (fun i j ↦ exchangePlane i ≤ exchangePlane j)
    (by intro i j k h h'; exact h.trans h')

/-- The strictly upper-block nilpotent radical of the same parabolic. -/
def exchangeUpperNilradical : LieSubalgebra ℂ Mat :=
  matrixSupportedLie (fun i j ↦ exchangePlane i < exchangePlane j)
    (by intro i j k h h'; exact h.trans h')

theorem exchangeUpperNilradical_le : exchangeUpperNilradical ≤ exchangeUpperParabolic := by
  intro X hX i j hij
  exact hX i j (fun h ↦ hij h.le)

/-- The original diagonal split matrix belongs to the specified parabolic. -/
def exchangeUpperSplit : exchangeUpperParabolic :=
  ⟨exchangeDiagonal, by
    intro i j hij
    have hne : i ≠ j := fun he ↦ hij (he ▸ le_rfl)
    exact Matrix.diagonal_apply_ne _ hne⟩

/-- Symplectic self-adjointness restricts to each quaternionic diagonal block. -/
theorem exchangePlaneMatrix_selfAdjoint (Y : p) (i : Fin 2) :
    (exchangePlaneMatrix i Y.val).transpose * Matrix.J (Fin 1) ℂ =
      Matrix.J (Fin 1) ℂ * exchangePlaneMatrix i Y.val := by
  have hY : Y.val.transpose * Matrix.J (Fin 2) ℂ = Matrix.J (Fin 2) ℂ * Y.val :=
    (mem_selfAdjointMatricesSubmodule (Matrix.J (Fin 2) ℂ) Y.val).mp Y.property.1
  ext j k
  have h := congrFun (congrFun hY (exchangePlaneIndex i j)) (exchangePlaneIndex i k)
  rcases j with j | j <;> rcases k with k | k <;>
    fin_cases j <;> fin_cases k <;> fin_cases i <;>
      simpa [exchangePlaneMatrix, exchangePlaneIndex, Matrix.J, Matrix.mul_apply,
        Matrix.one_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.sum_univ_one] using h

/-- The scalar diagonal block is obtained from the existing one-line theorem. -/
theorem exchangePlaneMatrix_noncompact_scalar (Y : p) (i : Fin 2) :
    exchangePlaneMatrix i Y.val = Y.val (.inl i) (.inl i) • 1 :=
  symplecticSelfAdjoint_finOne_eq_scalar _ (exchangePlaneMatrix_selfAdjoint Y i)

/-- The compact summand, expressed by the contracted mixed Casimir. -/
def exchangeUpperCompactPart (Y : p) : exchangeLie :=
  (1 / 2 : ℂ) • exchangeTraceGradient Y.val

/-- The specified parabolic summand of a noncompact matrix. -/
def exchangeUpperParabolicPart (Y : p) : exchangeUpperParabolic :=
  ⟨Y.val - (exchangeUpperCompactPart Y).val, by
    intro i j hij
    change (Y.val - (1 / 2 : ℂ) • (exchangeTraceGradient Y.val).val) i j = 0
    rw [exchangeTraceGradient_matrix]
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      first
      | exact (hij (by decide)).elim
      | simp [Ring.lie_def, exchangeDiagonal, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.diagonal, Matrix.smul_apply,
        Matrix.of_apply, Sum.inl_ne_inr, Sum.inr_ne_inl, smul_eq_mul] <;> ring⟩

theorem exchangeUpperParabolicPart_add_compact (Y : p) :
    (exchangeUpperParabolicPart Y).val + (exchangeUpperCompactPart Y).val = Y.val := by
  change Y.val - (exchangeUpperCompactPart Y).val + (exchangeUpperCompactPart Y).val = Y.val
  exact sub_add_cancel _ _

/-- After subtraction of the split scalar part, the parabolic summand
lies in the actual strictly upper-block nilpotent radical. -/
def exchangeUpperNilpotentPart (Y : p) : exchangeUpperNilradical :=
  ⟨(exchangeUpperParabolicPart Y).val -
      (exchangeFirstPlaneTrace Y.val / 2) • exchangeDiagonal, by
    have hdiag (i : Fin 2) : Y.val (.inr i) (.inr i) = Y.val (.inl i) (.inl i) := by
      have h := congrFun (congrFun (exchangePlaneMatrix_noncompact_scalar Y i)
        (.inr 0)) (.inr 0)
      simpa [exchangePlaneMatrix, exchangePlaneIndex, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul] using h
    have hB (i : Fin 2) : Y.val (.inl i) (.inr i) = 0 := by
      have h := congrFun (congrFun (exchangePlaneMatrix_noncompact_scalar Y i)
        (.inl 0)) (.inr 0)
      simpa [exchangePlaneMatrix, exchangePlaneIndex, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul] using h
    have hC (i : Fin 2) : Y.val (.inr i) (.inl i) = 0 := by
      have h := congrFun (congrFun (exchangePlaneMatrix_noncompact_scalar Y i)
        (.inr 0)) (.inl 0)
      simpa [exchangePlaneMatrix, exchangePlaneIndex, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul] using h
    have htr : Y.val (.inl 0) (.inl 0) + Y.val (.inl 1) (.inl 1) +
        (Y.val (.inr 0) (.inr 0) + Y.val (.inr 1) (.inr 1)) = 0 := by
      simpa [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Fin.sum_univ_two] using Y.property.2
    have hneg : Y.val (.inl 1) (.inl 1) = -Y.val (.inl 0) (.inl 0) := by
      rw [hdiag 0, hdiag 1] at htr
      linear_combination (1 / 2 : ℂ) * htr
    have htrace : exchangeFirstPlaneTrace Y.val =
        Y.val (.inl 0) (.inl 0) + Y.val (.inr 0) (.inr 0) := rfl
    intro i j hij
    change (Y.val - (1 / 2 : ℂ) • (exchangeTraceGradient Y.val).val -
      (exchangeFirstPlaneTrace Y.val / 2) • exchangeDiagonal) i j = 0
    rw [exchangeTraceGradient_matrix, htrace]
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      first
      | exact (hij (by decide)).elim
      | simp [Ring.lie_def, exchangeDiagonal, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.diagonal, Matrix.smul_apply,
        Matrix.of_apply, Sum.inl_ne_inr, Sum.inr_ne_inl,
        smul_eq_mul, hdiag, hB, hC, hneg] <;> ring⟩

/-- The complete parabolic decomposition retains the original split matrix
and the original strictly upper-block nilpotent radical. -/
theorem exchangeUpperParabolicPart_eq_split_add_nilpotent (Y : p) :
    exchangeUpperParabolicPart Y =
      (exchangeFirstPlaneTrace Y.val / 2) • exchangeUpperSplit +
        LieSubalgebra.inclusion exchangeUpperNilradical_le (exchangeUpperNilpotentPart Y) := by
  apply Subtype.ext
  change (exchangeUpperParabolicPart Y).val =
    (exchangeFirstPlaneTrace Y.val / 2) • exchangeDiagonal +
      ((exchangeUpperParabolicPart Y).val -
        (exchangeFirstPlaneTrace Y.val / 2) • exchangeDiagonal)
  abel

end ClassicalFPP.SectionFive
