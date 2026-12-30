import ClassicalFPP.SectionNineDirections
import ClassicalFPP.SectionNineTrace
import ClassicalFPP.CartanEigenspaces
import ClassicalFPP.SectionSixMatrixWeights

/-! The symmetric pair (sl(N),so(N)) in paired complex coordinates. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n

def opposite : J → J := Sum.map id Sum.swap

theorem opposite_twice : Function.Involutive (opposite (n := n) (odd := odd)) := by
  rintro (i | (i|i)) <;> rfl

def entries (x : Fin n → ℂ) : J → ℂ := Sum.elim 0 (Sum.elim x (-x))

structure Matrices (D : CompactWeightData P) (n : ℕ) (odd : Bool) where
  phi : (ℂ ⊗[ℝ] g₀) →ₗ⁅ℂ⁆ Matrix (Fin odd.toNat ⊕ Fin n ⊕ Fin n)
    (Fin odd.toNat ⊕ Fin n ⊕ Fin n) ℂ
  injective : Function.Injective phi
  units (i j : Fin odd.toNat ⊕ Fin n ⊕ Fin n) : i ≠ j → ∃ X, phi X = Matrix.single i j 1
  theta (X : ℂ ⊗[ℝ] g₀) (i j : Fin odd.toNat ⊕ Fin n ⊕ Fin n) :
    phi (complexificationLieEquiv P.theta X) i j = -phi X (opposite j) (opposite i)
  q : D.h ≃ₗ[ℂ] (Fin n → ℂ)
  diagonal (Y : D.h) : phi ((Y : P.k) : ℂ ⊗[ℝ] g₀) = Matrix.diagonal (entries (q Y))
  order : StrictAnti fun i ↦ (q D.positiveElement i).re
  nonneg (i : Fin n) : 0 ≤ (q D.positiveElement i).re

namespace Matrices
variable (C : Matrices D n odd)
def compact : P.k →ₗ⁅ℂ⁆ Matrix J J ℂ := C.phi.comp P.k.incl

theorem compact_injective : Function.Injective C.compact :=
  fun _ _ he ↦ Subtype.ext (C.injective he)

theorem vanishes (X : P.k) (i : J) : C.compact X i (opposite i) = 0 := by
  have h := C.theta X.val i (opposite i)
  rw [(cartan_compact_iff_complexTheta_fixed P _).mp X.property,opposite_twice] at h
  exact (mul_eq_zero.mp (show (2 : ℂ) * C.phi X.val i (opposite i) = 0 by
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h)).resolve_left (by norm_num)

theorem bracket (T : D.h) (x : 𝔤) (i j : J) :
    C.phi ⁅((T : P.k) : 𝔤),x⁆ i j =
      (entries (C.q T) i - entries (C.q T) j) * C.phi x i j := by
  rw [C.phi.map_lie,C.diagonal,Ring.lie_def,Matrix.sub_apply,
    Matrix.diagonal_mul,Matrix.mul_diagonal]
  ring

def coord : J → Module.Dual ℂ D.h :=
  Sum.elim 0 (Sum.elim (fun j ↦ weight C.q (axis j)) (fun j ↦ -weight C.q (axis j)))

theorem axis_eval (i) (T : D.h) : weight C.q (axis i) T = C.q T i := by
  simp [weight_eval, apply_ite Complex.ofReal,ite_mul]

theorem coord_eval (i : J) (T : D.h) : C.coord i T = entries (C.q T) i := by
  rcases i with i|(i|i) <;> simp [coord,entries,C.axis_eval]

theorem entry (T : D.h) (x : P.k) (i j : J) :
    C.compact ⁅T,x⁆ i j = (C.coord i T - C.coord j T) * C.compact x i j := by
  rw [C.coord_eval,C.coord_eval]
  exact C.bracket T x.val i j

theorem trace_pair (T Y : D.h) :
    (C.compact T.val * C.compact Y.val).trace = 2 * ∑ j, C.q T j * C.q Y j := by
  change (C.phi T.val.val * C.phi Y.val.val).trace = _
  rw [C.diagonal,C.diagonal]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul,Matrix.diagonal_apply_eq,
    Fintype.sum_sum_type,entries,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,neg_mul_neg,
    Pi.zero_apply,zero_mul,Finset.sum_const_zero]
  ring

def traceCoordinates : TraceCoordinates D n (J) :=
  ⟨C.q,C.compact,C.compact_injective,C.coord,C.entry,C.trace_pair⟩

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
