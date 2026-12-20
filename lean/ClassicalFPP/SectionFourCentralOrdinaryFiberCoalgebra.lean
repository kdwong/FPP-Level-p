import ClassicalFPP.SectionFourCentralOrdinaryCompactFiberEquiv
import TauCeti.Algebra.Coalgebra.Convolution

/-! Rational defining coefficients on every actual ordinary-Levi fiber. -/

noncomputable section

open Matrix WithConv
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

local notation "O" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs

/-- The universal orthogonal matrix on one actual positive split fiber. -/
def centralOrdinaryRealFiberCoefficient (q : Fin (n - s)) :
    Matrix {i : Fin n // centralSplitAxis s hs i = q}
      {i : Fin n // centralSplitAxis s hs i = q} O :=
  centralOriginalOrdinaryCompactPointFiberMatrix s hs O (AlgHom.id ℝ O) q

theorem centralOrdinaryRealFiberCoefficient_map
    {S : Type} [CommRing S] [Algebra ℝ S] (f : O →ₐ[ℝ] S)
    (q : Fin (n - s)) :
    (centralOrdinaryRealFiberCoefficient s hs q).map f =
      centralOriginalOrdinaryCompactPointFiberMatrix s hs S f q := by
  simpa only [centralOrdinaryRealFiberCoefficient, AlgHom.comp_id] using
    (centralOrdinaryCompactFiberPoints_natural s hs O f (AlgHom.id ℝ O) q).symm

/-- The counit is the identity matrix, including every finite component
of the original compact stabilizer. -/
theorem centralOrdinaryRealFiberCoefficient_counit (q : Fin (n - s)) :
    (centralOrdinaryRealFiberCoefficient s hs q).map (Bialgebra.counitAlgHom ℝ O) = 1 := by
  rw [centralOrdinaryRealFiberCoefficient_map]
  have h := congrArg (fun K : centralOrdinaryCompactFiberGroups s hs ℝ ↦ (K q).val)
    (map_one (centralOrdinaryCompactFiberPointsMulEquiv s hs ℝ))
  exact h

/-- Multiplication of the full compact group gives the matrix
comultiplication identity on each actual split fiber. -/
theorem centralOrdinaryRealFiberCoefficient_comul (q : Fin (n - s)) :
    (centralOrdinaryRealFiberCoefficient s hs q).map (Bialgebra.comulAlgHom ℝ O) =
      (centralOrdinaryRealFiberCoefficient s hs q).map
          (Algebra.TensorProduct.includeLeft : O →ₐ[ℝ] O ⊗[ℝ] O) *
        (centralOrdinaryRealFiberCoefficient s hs q).map
          (Algebra.TensorProduct.includeRight : O →ₐ[ℝ] O ⊗[ℝ] O) := by
  rw [centralOrdinaryRealFiberCoefficient_map, centralOrdinaryRealFiberCoefficient_map,
    centralOrdinaryRealFiberCoefficient_map]
  let l : WithConv (O →ₐ[ℝ] O ⊗[ℝ] O) := toConv Algebra.TensorProduct.includeLeft
  let r : WithConv (O →ₐ[ℝ] O ⊗[ℝ] O) := toConv Algebra.TensorProduct.includeRight
  have h := congrArg (fun K : centralOrdinaryCompactFiberGroups s hs (O ⊗[ℝ] O) ↦
      (K q).val)
    (map_mul (centralOrdinaryCompactFiberPointsMulEquiv s hs (O ⊗[ℝ] O)) l r)
  change centralOriginalOrdinaryCompactPointFiberMatrix s hs (O ⊗[ℝ] O)
      (l * r).ofConv q =
    centralOriginalOrdinaryCompactPointFiberMatrix s hs (O ⊗[ℝ] O) l.ofConv q *
      centralOriginalOrdinaryCompactPointFiberMatrix s hs (O ⊗[ℝ] O) r.ofConv q at h
  have he : l * r = toConv (Bialgebra.comulAlgHom ℝ O) :=
    (TauCeti.Bialgebra.comulPoint_eq_include_mul (R := ℝ) (H := O)).symm
  rw [he] at h
  exact h

theorem centralOrdinaryRealFiberCoefficient_orthogonal (q : Fin (n - s)) :
    (centralOrdinaryRealFiberCoefficient s hs q).transpose *
      centralOrdinaryRealFiberCoefficient s hs q = 1 :=
  centralOriginalOrdinaryCompactPointFiberMatrix_orthogonal s hs O (AlgHom.id ℝ O) q

end ClassicalFPP.SectionFour
