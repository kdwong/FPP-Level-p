import SharedGK.Modules.Basic
import ClassicalFPP.SectionSixCompactUnitaryDefining
import Mathlib.LinearAlgebra.UnitaryGroup

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open Matrix TauCeti.GeneralLinear

variable {n : ℕ} (i : Fin n) {A : Type} [CommRing A]

/-- Multiplication of the distinguished row by the scalar z. -/
def rowScalar (z : A) : Matrix (Fin n) (Fin n) A :=
  diagonal (fun j ↦ if j = i then z else 1)

theorem rowScalar_det (z : A) : (rowScalar i z).det = z := by
  simp [rowScalar,det_diagonal]

theorem rowScalar_one : rowScalar i (1 : A) = 1 := by
  simp [rowScalar]

theorem rowScalar_map {C : Type} [CommRing C] [Algebra ℂ A] [Algebra ℂ C]
    (f : A →ₐ[ℂ] C) (z : A) : (rowScalar i z).map f = rowScalar i (f z) := by
  ext j k
  simp only [rowScalar, Matrix.map_apply, diagonal_apply, apply_ite f, map_one, map_zero]

theorem rowScalar_diagonal (z : A) (d : Fin n → A) :
    Commute (rowScalar i z) (diagonal d) := by
  unfold rowScalar
  change diagonal (fun j ↦ if j = i then z else 1) * diagonal d =
    diagonal d * diagonal (fun j ↦ if j = i then z else 1)
  rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  funext j
  exact mul_comm _ _

theorem rowScalar_unitary (z : ℂ) (h : z ∈ unitary ℂ) :
    rowScalar i z ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (rowScalar i z).conjTranspose * rowScalar i z = 1
  rw [rowScalar,diagonal_conjTranspose,diagonal_mul_diagonal]
  change diagonal _ = diagonal (fun _ ↦ (1 : ℂ))
  apply congrArg diagonal
  funext j
  by_cases e : j = i
  · simpa [e] using h.1
  · simp [e]

theorem rowScalar_preserves (U : Matrix (Fin n) (Fin n) ℂ)
    (z : ℂ) (hz : z * U.det = 1) (hu : U ∈ unitary _) :
    rowScalar i z * U ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := by
  have hd := Matrix.det_of_mem_unitary hu
  have h : z = star U.det := by
    calc
      z = z * (U.det * star U.det) := by rw [hd.2,mul_one]
      _ = star U.det := by rw [← mul_assoc,hz,one_mul]
  rw [h]
  exact Submonoid.mul_mem _ (rowScalar_unitary i _ (by
    constructor
    · rw [star_star]; exact hd.2
    · rw [star_star]; exact hd.1)) hu

end ClassicalFPP.CompactFactor
