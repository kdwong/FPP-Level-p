import ClassicalFPP.SectionFourCentralOrdinaryComplexFiberCoalgebra
import ClassicalFPP.SectionFourCentralOrdinaryPlaneCoordinates
import ClassicalFPP.SectionFourDefiningComodule
import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate

/-! The actual rational defining representation on each paired plane. -/

noncomputable section

open Module Matrix TauCeti.Comodule TauCeti.GeneralLinear
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

local notation "B" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs

/-- The actual universal compact matrix of a paired plane in its ordered
original real frame. -/
def centralOrdinaryPlaneCompactCoefficient (q : Fin (n - s)) (hq : q.val < s) :
    Matrix (Fin 2) (Fin 2) B :=
  (centralOrdinaryComplexFiberCoefficient s hs q).submatrix
    (centralOrdinaryPlaneIndex s hs q hq) (centralOrdinaryPlaneIndex s hs q hq)

theorem centralOrdinaryPlaneCompactCoefficient_comul
    (q : Fin (n - s)) (hq : q.val < s) (i j : Fin 2) :
    Coalgebra.comul (R := ℂ) (centralOrdinaryPlaneCompactCoefficient s hs q hq i j) =
      ∑ l, centralOrdinaryPlaneCompactCoefficient s hs q hq i l ⊗ₜ[ℂ]
        centralOrdinaryPlaneCompactCoefficient s hs q hq l j := by
  let e := centralOrdinaryPlaneIndex s hs q hq
  change Coalgebra.comul (R := ℂ)
    (centralOrdinaryComplexFiberCoefficient s hs q (e i) (e j)) = _
  rw [centralOrdinaryComplexFiberCoefficient_comul]
  exact (e.sum_comp (fun l ↦ centralOrdinaryComplexFiberCoefficient s hs q (e i) l ⊗ₜ[ℂ]
    centralOrdinaryComplexFiberCoefficient s hs q l (e j))).symm

theorem centralOrdinaryPlaneCompactCoefficient_counit
    (q : Fin (n - s)) (hq : q.val < s) (i j : Fin 2) :
    Coalgebra.counit (R := ℂ) (centralOrdinaryPlaneCompactCoefficient s hs q hq i j) =
      if i = j then 1 else 0 := by
  change Coalgebra.counit (R := ℂ) (centralOrdinaryComplexFiberCoefficient s hs q
    (centralOrdinaryPlaneIndex s hs q hq i) (centralOrdinaryPlaneIndex s hs q hq j)) = _
  rw [centralOrdinaryComplexFiberCoefficient_counit]
  simp only [Equiv.apply_eq_iff_eq]

theorem centralOrdinaryPlaneCompactCoefficient_orthogonal
    (q : Fin (n - s)) (hq : q.val < s) :
    (centralOrdinaryPlaneCompactCoefficient s hs q hq).transpose *
      centralOrdinaryPlaneCompactCoefficient s hs q hq = 1 := by
  let e := (centralOrdinaryPlaneIndex s hs q hq).symm
  have h := congrArg (Matrix.reindexRingEquiv B e)
    (centralOrdinaryComplexFiberCoefficient_orthogonal s hs q)
  simp only [map_mul, map_one, Matrix.coe_reindexRingEquiv] at h
  rw [← Matrix.transpose_reindex] at h
  exact h

/-- The defining rational action of the entire compact ordinary Levi
on the selected paired plane. -/
def centralOrdinaryPlaneDefiningRepresentation
    (q : Fin (n - s)) (hq : q.val < s) : TauCeti.Comodule ℂ B (Fin 2 → ℂ) :=
  definingMatrixComodule (centralOrdinaryPlaneCompactCoefficient s hs q hq)
    (centralOrdinaryPlaneCompactCoefficient_comul s hs q hq)
    (centralOrdinaryPlaneCompactCoefficient_counit s hs q hq)

/-- The actual compact plane projection as a rational coordinate map. -/
def centralOrdinaryPlaneDefiningCoordinate
    (q : Fin (n - s)) (hq : q.val < s) : coordinateHopfAlgebra ℂ 2 →ₐc[ℂ] B := by
  letI := centralOrdinaryPlaneDefiningRepresentation s hs q hq
  exact coordinateBialgHom (Pi.basisFun ℂ (Fin 2))

theorem centralOrdinaryPlaneDefiningCoordinate_matrix
    (q : Fin (n - s)) (hq : q.val < s) :
    (genericMatrix ℂ 2).map (centralOrdinaryPlaneDefiningCoordinate s hs q hq) =
      centralOrdinaryPlaneCompactCoefficient s hs q hq := by
  letI := centralOrdinaryPlaneDefiningRepresentation s hs q hq
  ext i j
  change coordinateBialgHom (Pi.basisFun ℂ (Fin 2)) (genericMatrix ℂ 2 i j) = _
  rw [genericMatrix_apply, coordinateBialgHom_X]
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) B ↦ M i j)
    (definingMatrixComodule_coefficients (centralOrdinaryPlaneCompactCoefficient s hs q hq)
      (centralOrdinaryPlaneCompactCoefficient_comul s hs q hq)
      (centralOrdinaryPlaneCompactCoefficient_counit s hs q hq))

end ClassicalFPP.SectionFour
