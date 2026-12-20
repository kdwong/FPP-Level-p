import ClassicalFPP.SectionFourCentralResidualAdjoint
import ClassicalFPP.IntegerRootSignEvaluation

/-! The actual scalar of a residual compact sign on every common
Cartan root line. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "h" => centralCommonCartan s hs
local notation "C" => centralCommonCoordinates s hs
local notation "z" => centralCommonCartanCoordinates s hs

/-- A residual sign acts by the coordinate character of the same
actual root. The adjoint action is the given rational compact action. -/
theorem centralResidualCompact_root_scalar
    (U : centralOrdinaryCompactFiberGroups s hs ℂ)
    (hU : ∀ q : Fin (n - s), q.val < s → (U q).val = 1)
    (F : (h).root ≃ {v : Fin n → ℤ // v ∈ integerSymplecticRootSet n})
    (hF : ∀ (beta : (h).root) (H : h),
      beta.1 H = integerCoordinateFunctional (z) (F beta).val H)
    (beta : (h).root) (X : g) (hX : X ∈ rootSpace (h) (beta.1 : (h) → ℂ)) :
    atPoint (centralOrdinaryCompactComplexFiberPoint s hs U)
        (centralOriginalOrdinaryAmbientPair s hs).adjoint X =
      integerRootSignValue (centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (U q).val)).diag
        (F beta).val • X := by
  let eps := (centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (U q).val)).diag
  have hsquare (i : Fin n) : eps i ^ 2 = 1 :=
    centralFiberAssembly_diagonal_square s hs U hU i
  apply (C).injective
  apply Subtype.ext
  rw [map_smul]
  change ((C) (atPoint (centralOrdinaryCompactComplexFiberPoint s hs U)
    (centralOriginalOrdinaryAmbientPair s hs).adjoint X)).val =
      integerRootSignValue eps (F beta).val • ((C) X).val
  rw [centralResidualCompact_adjoint_matrix s hs U hU]
  ext p q
  simp only [Matrix.fromBlocks_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul]
  by_cases hzero : ((C) X).val p q = 0
  · simp [hzero]
  · have hv : (F beta).val = integerSymplecticRoot p q := by
      apply integerCoordinateFunctional_injective (z)
      ext H
      exact (hF beta H).symm.trans
        ((centralCommon_root_matrix_entry s hs beta X hX p q hzero H).trans
          (integerCoordinateFunctional_root (z) p q H).symm)
    rw [hv, integerRootSignValue_symplecticRoot eps hsquare p q]
    cases p <;> cases q <;> dsimp only [Sum.elim, eps, id_eq] <;> ring

end ClassicalFPP.SectionFour
