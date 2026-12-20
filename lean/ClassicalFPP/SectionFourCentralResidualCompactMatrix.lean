import ClassicalFPP.SectionFourCentralOrdinaryFactorAdjoint
import ClassicalFPP.SectionFourCentralOrdinaryLineCharacters

/-! The actual compact matrices after the paired orthogonal factors
are fixed to the identity. The remaining factors are coordinate signs. -/

noncomputable section
open Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
    {R : Type} [CommRing R] [Algebra ℝ R]

local notation "Fib" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})

/-- Restriction of the assembled matrix to an actual split-axis fiber. -/
theorem centralFiberAssembly_fiber_entry
    (F : ∀ q : Fin (n - s), Matrix (Fib q) (Fib q) R)
    (q : Fin (n - s)) (i j : Fib q) :
    centralOrdinaryCompactFiberAssembly s hs F i.val j.val = F q i j := by
  let e := Equiv.sigmaFiberEquiv (centralSplitAxis s hs)
  have hi : e.symm i.val = ⟨q, i⟩ := by
    apply e.injective
    change e (e.symm i.val) = i.val
    exact e.apply_symm_apply _
  have hj : e.symm j.val = ⟨q, j⟩ := by
    apply e.injective
    change e (e.symm j.val) = j.val
    exact e.apply_symm_apply _
  change Matrix.blockDiagonal' F (e.symm i.val) (e.symm j.val) = _
  rw [hi, hj, Matrix.blockDiagonal'_apply_eq]

/-- Identity on every two-dimensional fiber makes the entire positive
compact block diagonal. -/
theorem centralFiberAssembly_diagonal
    (F : ∀ q : Fin (n - s), Matrix (Fib q) (Fib q) R)
    (hF : ∀ q : Fin (n - s), q.val < s → F q = 1) :
    centralOrdinaryCompactFiberAssembly s hs F =
      Matrix.diagonal (centralOrdinaryCompactFiberAssembly s hs F).diag := by
  let e := Equiv.sigmaFiberEquiv (centralSplitAxis s hs)
  have hd : (Matrix.blockDiagonal' F).IsDiag := by
    intro ⟨q, i⟩ ⟨r, j⟩ hne
    by_cases hqr : q = r
    · subst r
      rw [Matrix.blockDiagonal'_apply_eq]
      by_cases hq : q.val < s
      · rw [hF q hq]
        apply Matrix.one_apply_ne
        intro hij
        exact hne (congrArg (Sigma.mk q) hij)
      · have hi := (centralSplitAxis_eq_iff s hs q i.val).mp i.property
        have hj := (centralSplitAxis_eq_iff s hs q j.val).mp j.property
        have he : i = j := Subtype.ext (by rcases hi with hi | ⟨hi, _⟩ <;>
          rcases hj with hj | ⟨hj, _⟩ <;> first | exact hi.trans hj.symm | omega)
        exact (hne (congrArg (Sigma.mk q) he)).elim
    · exact Matrix.blockDiagonal'_apply_ne F i j hqr
  have hA : (centralOrdinaryCompactFiberAssembly s hs F).IsDiag := by
    intro i j hij
    change Matrix.blockDiagonal' F (e.symm i) (e.symm j) = 0
    exact hd (fun he ↦ hij (e.symm.injective he))
  exact hA.diagonal_diag.symm

/-- Each diagonal entry on a paired fiber is one. -/
theorem centralFiberAssembly_paired_diagonal
    (F : ∀ q : Fin (n - s), Matrix (Fib q) (Fib q) R)
    (hF : ∀ q : Fin (n - s), q.val < s → F q = 1)
    (i : Fin n) (hi : (centralSplitAxis s hs i).val < s) :
    centralOrdinaryCompactFiberAssembly s hs F i i = 1 := by
  let q := centralSplitAxis s hs i
  let a : Fib q := ⟨i, rfl⟩
  rw [show centralOrdinaryCompactFiberAssembly s hs F i i = F q a a from
    centralFiberAssembly_fiber_entry s hs F q a a, hF q hi]
  simp

/-- The diagonal entries agree on paired axes. -/
theorem centralFiberAssembly_diagonal_paired
    (F : ∀ q : Fin (n - s), Matrix (Fib q) (Fib q) R)
    (hF : ∀ q : Fin (n - s), q.val < s → F q = 1) (i : Fin n) :
    centralOrdinaryCompactFiberAssembly s hs F (centralPairedAxes s hs i)
        (centralPairedAxes s hs i) = centralOrdinaryCompactFiberAssembly s hs F i i := by
  let q := centralSplitAxis s hs i
  by_cases hq : q.val < s
  · rw [centralFiberAssembly_paired_diagonal s hs F hF _
      (by simpa only [centralSplitAxis_paired] using hq),
      centralFiberAssembly_paired_diagonal s hs F hF i hq]
  · have hi := (centralSplitAxis_eq_iff s hs q i).mp (show centralSplitAxis s hs i = q from rfl)
    have hp := (centralSplitAxis_eq_iff s hs q (centralPairedAxes s hs i)).mp
      (centralSplitAxis_paired s hs i)
    have he : centralPairedAxes s hs i = i := by
      rcases hi with hi | ⟨hi, _⟩ <;> rcases hp with hp | ⟨hp, _⟩ <;>
        first | exact hp.trans hi.symm | omega
    rw [he]

/-- Every residual diagonal entry is an actual coordinate sign. -/
theorem centralFiberAssembly_diagonal_square
    (F : centralOrdinaryCompactFiberGroups s hs R)
    (hF : ∀ q : Fin (n - s), q.val < s → (F q).val = 1) (i : Fin n) :
    (centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (F q).val) i i) ^ 2 = 1 := by
  let A := centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (F q).val)
  have hd : A = Matrix.diagonal A.diag := centralFiberAssembly_diagonal s hs _ hF
  have ho := centralOrdinaryCompactFiberAssembly_orthogonal s hs
    (fun q ↦ (F q).val) (fun q ↦ (Matrix.mem_orthogonalGroup_iff' _ _).mp (F q).property)
  change A.transpose * A = 1 at ho
  rw [hd, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal] at ho
  have he := congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ M i i) ho
  simpa only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Matrix.diag_apply, pow_two] using he

/-- The defining fiber coefficients evaluate to the prescribed full
orthogonal matrices at the genuine compact point. -/
theorem centralOrdinaryComplexFiberPoint_coefficient
    (F : centralOrdinaryCompactFiberGroups s hs ℂ) (q : Fin (n - s)) :
    (centralOrdinaryComplexFiberCoefficient s hs q).map
      (centralOrdinaryCompactComplexFiberPoint s hs F) = (F q).val := by
  let p := centralOrdinaryCompactComplexFiberPoint s hs F
  let r := centralOrdinaryCompactFiberRealizationPoint s hs
    (fun q ↦ (F q).val) (fun q ↦ (Matrix.mem_orthogonalGroup_iff' _ _).mp (F q).property)
  have hp : (p.restrictScalars ℝ).comp
      (Algebra.TensorProduct.includeRight : centralOriginalOrdinaryCompactCoordinateAlgebra s hs →ₐ[ℝ]
        ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs) = r := by
    ext x
    change (AlgHom.liftEquiv ℝ ℂ (centralOriginalOrdinaryCompactCoordinateAlgebra s hs) ℂ r)
      ((1 : ℂ) ⊗ₜ[ℝ] x) = r x
    rw [AlgHom.liftEquiv_tmul, one_smul]
  rw [centralOrdinaryComplexFiberCoefficient_real]
  change (centralOriginalOrdinaryCompactPointFiberMatrix s hs
    (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
    Algebra.TensorProduct.includeRight q).map (p.restrictScalars ℝ) = _
  rw [← centralOrdinaryCompactFiberPoints_natural, hp]
  exact centralOrdinaryCompactFiberRealizationPoint_fiber s hs ℂ _ _ q

end ClassicalFPP.SectionFour
