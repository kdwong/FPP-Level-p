import ClassicalFPP.SectionNineCompactCoordinates
import ClassicalFPP.PairedDiagonal
import ClassicalFPP.CartanEigenspaces

/-! The standard complex matrices of the real form SU*(2n) and the
symplectic involution. Both summands of the index set have size n. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeC
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
open ClassicalFPP.SectionEight Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "J" => Fin n ⊕ Fin n

def sign : J → ℂ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)

theorem sign_swap (i : J) : sign (opposite i) = -sign i := by
  cases i <;> simp [opposite, sign]

theorem sign_sq (i : J) : sign i * sign i = 1 := by
  cases i <;> simp [sign]

/-- The matrix realization, its Cartan involution, and the compact
Cartan in the chamber with strictly decreasing positive coordinates. -/
structure Matrices (D : CompactWeightData P) (n : ℕ) where
  phi : (ℂ ⊗[ℝ] g₀) →ₗ⁅ℂ⁆ Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ
  injective : Function.Injective phi
  units (i j : Fin n ⊕ Fin n) : i ≠ j → ∃ X, phi X = Matrix.single i j 1
  theta (X : ℂ ⊗[ℝ] g₀) (i j : Fin n ⊕ Fin n) :
    phi (complexificationLieEquiv P.theta X) i j =
      -(sign i * sign j * phi X (opposite j) (opposite i))
  q : D.h ≃ₗ[ℂ] (Fin n → ℂ)
  diagonal (Y : D.h) : phi ((Y : P.k) : ℂ ⊗[ℝ] g₀) = Matrix.diagonal (diagonalEntries (q Y))
  order : StrictAnti fun i ↦ (q D.positiveElement i).re
  positive (i) : 0 < (q D.positiveElement i).re

namespace Matrices
variable (C : Matrices D n)

section Noncompact
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

theorem noncompact (X : 𝔤) :
    X ∈ P.p ↔ ∀ i j, C.phi X i j = sign i * sign j * C.phi X (opposite j) (opposite i) := by
  rw [cartan_noncompact_iff_complexTheta_neg (P := P) X]
  constructor
  · intro h i j
    have he := C.theta X i j
    rw [h,map_neg, Matrix.neg_apply] at he
    exact neg_injective he
  intro h
  apply C.injective
  ext i j
  rw [C.theta,map_neg,Matrix.neg_apply,h i j]

theorem vanishes {X : 𝔤} (hp : X ∈ P.p) (i : J) : C.phi X i (opposite i) = 0 := by
  have he := (C.noncompact X).mp hp i (opposite i)
  rw [opposite_twice i,sign_swap,mul_neg,sign_sq,neg_one_mul] at he
  apply (mul_eq_zero.mp (show (2 : ℂ) * C.phi X i (opposite i) = 0 from by
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he)).resolve_left
  norm_num

end Noncompact

theorem bracket (T : D.h) (x : 𝔤) (i j : J) :
    C.phi ⁅((T : P.k) : 𝔤),x⁆ i j =
      (diagonalEntries (C.q T) i - diagonalEntries (C.q T) j) * C.phi x i j := by
  rw [C.phi.map_lie, C.diagonal, Ring.lie_def, Matrix.sub_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

def compact : P.k →ₗ⁅ℂ⁆ Matrix J J ℂ := C.phi.comp P.k.incl

theorem compact_injective : Function.Injective C.compact :=
  fun _ _ he ↦ Subtype.ext (C.injective he)

def coord (i : J) : Module.Dual ℂ D.h :=
  Sum.elim (fun j ↦ weight C.q (axis j)) (fun j ↦ -weight C.q (axis j)) i

theorem axis_eval (i) (T : D.h) : weight C.q (axis i) T = C.q T i := by
  simp [weight_eval, apply_ite Complex.ofReal, ite_mul]

theorem coord_eval (i) (T : D.h) : C.coord i T = diagonalEntries (C.q T) i := by
  cases i <;> simp [coord,diagonalEntries,C.axis_eval]

theorem entry (T : D.h) (x : P.k) (i j : J) :
    C.compact ⁅T,x⁆ i j = (C.coord i T - C.coord j T) * C.compact x i j := by
  rw [C.coord_eval, C.coord_eval]
  exact C.bracket T x.val i j

end Matrices
end TypeC
end ClassicalFPP.SectionNine
