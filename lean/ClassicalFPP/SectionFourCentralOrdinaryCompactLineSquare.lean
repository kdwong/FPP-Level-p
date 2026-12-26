import ClassicalFPP.SectionFourCentralOrdinaryCompactFiberOrthogonal

/-! The one-dimensional ordinary-Levi compact factors have square one. -/

noncomputable section

open Matrix
open scoped Classical

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

/-- The distinguished coordinate in each positive split-axis fiber. -/
def centralSplitAxisFiberRepresentative (q : Fin (n - s)) :
    {i : Fin n // centralSplitAxis s hs i = q} :=
  ⟨centralSplitAxisRepresentative s q,
    (centralSplitAxis_eq_iff s hs q _).mpr (Or.inl rfl)⟩

/-- On each unpaired axis, the generic full compact ordinary-Levi entry
has square one over its entire coordinate algebra. -/
theorem centralOriginalOrdinaryCompact_line_square_one
    (q : Fin (n - s)) (hq : s ≤ q.val) :
    let O := centralOriginalOrdinaryCompactCoordinateAlgebra s hs
    let C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
      (centralRealCartanChange s hs).val.map (algebraMap ℝ O)
    let Cinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
      ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O)
    let A := (Cinv * centralOriginalOrdinaryGenericMatrix s hs * C).toBlocks₁₁
    let e := (Equiv.sigmaFiberEquiv (centralSplitAxis s hs)).symm
    let Aq := Matrix.blockDiag' (Matrix.reindex e e A) q
    (Aq (centralSplitAxisFiberRepresentative s hs q)
      (centralSplitAxisFiberRepresentative s hs q)) ^ 2 = 1 := by
  let O := centralOriginalOrdinaryCompactCoordinateAlgebra s hs
  let C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
    (centralRealCartanChange s hs).val.map (algebraMap ℝ O)
  let Cinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
    ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O)
  let A := (Cinv * centralOriginalOrdinaryGenericMatrix s hs * C).toBlocks₁₁
  let e := (Equiv.sigmaFiberEquiv (centralSplitAxis s hs)).symm
  let Aq := Matrix.blockDiag' (Matrix.reindex e e A) q
  let r := centralSplitAxisFiberRepresentative s hs q
  have hcard : Fintype.card {i : Fin n // centralSplitAxis s hs i = q} = 1 := by
    rw [centralSplitAxis_fiber_card s hs q]
    simp [not_lt.mpr hq]
  letI : Subsingleton {i : Fin n // centralSplitAxis s hs i = q} :=
    Fintype.card_le_one_iff_subsingleton.mp (hcard.le)
  have hu : (Finset.univ : Finset {i : Fin n // centralSplitAxis s hs i = q}) = {r} := by
    ext i
    simp [Subsingleton.elim i r]
  have horth : Aq.transpose * Aq = 1 :=
    centralOriginalOrdinaryCompact_fiber_orthogonal s hs q
  have he := congrArg (fun M : Matrix _ _ O ↦ M r r) horth
  rw [Matrix.mul_apply, hu] at he
  simpa only [Finset.sum_singleton, Matrix.transpose_apply, Matrix.one_apply,
    if_true, pow_two] using he

end ClassicalFPP.SectionFour
