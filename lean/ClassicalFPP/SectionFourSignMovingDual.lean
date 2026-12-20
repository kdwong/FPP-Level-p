import ClassicalFPP.SectionFourMovingSignEvaluation
import ClassicalFPP.SectionFourDualPieriRoots
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! The symmetric tensor representing the moving split differential. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {I L : Type*} [Fintype I] [DecidableEq I]

local notation "V₁" => ⋀[ℂ]^1 (I → ℂ)

/-- Degree-one exterior tensors are matrices. A simple tensor gives the
outer product of its two vectors. -/
def signDegreeOneMatrixEquiv : (V₁ ⊗[ℂ] V₁) ≃ₗ[ℂ] Matrix I I ℂ :=
  (TensorProduct.congr (exteriorPower.oneEquiv ℂ (I → ℂ))
    (exteriorPower.oneEquiv ℂ (I → ℂ))).trans
    ((TensorProduct.piScalarRight ℂ ℂ (I → ℂ) I).trans
      (Matrix.transposeLinearEquiv I I ℂ ℂ))

theorem signDegreeOneMatrixEquiv_tmul (x y : V₁) :
    signDegreeOneMatrixEquiv (x ⊗ₜ[ℂ] y) = Matrix.vecMulVec
      (exteriorPower.oneEquiv ℂ (I → ℂ) x) (exteriorPower.oneEquiv ℂ (I → ℂ) y) := by
  ext i j
  rw [signDegreeOneMatrixEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul]
  exact mul_comm _ _

/-- Simultaneous changes on the two factors correspond to matrix congruence. -/
theorem signDegreeOneMatrixEquiv_congruence (A : Matrix I I ℂ) (z : V₁ ⊗[ℂ] V₁) :
    signDegreeOneMatrixEquiv (TensorProduct.map (exteriorPower.map 1 A.mulVecLin)
      (exteriorPower.map 1 A.mulVecLin) z) = A * signDegreeOneMatrixEquiv z * A.transpose := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, Matrix.mul_add, Matrix.add_mul]
  | tmul x y =>
    have h (u : V₁) : exteriorPower.oneEquiv ℂ (I → ℂ) (exteriorPower.map 1 A.mulVecLin u) =
        A.mulVec (exteriorPower.oneEquiv ℂ (I → ℂ) u) :=
      LinearMap.congr_fun (exteriorPower.oneEquiv_naturality A.mulVecLin) u
    simp only [TensorProduct.map_tmul, signDegreeOneMatrixEquiv_tmul, h]
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

/-- The symmetric matrix supported on the single diagonal coordinate `i`. -/
def signDiagonalSquare (i : I) : symmetricMatrices I :=
  ⟨Matrix.single i i 1, by
    change (Matrix.single i i (1 : ℂ)).transpose = Matrix.single i i 1
    rw [Matrix.transpose_single]⟩

/-- The sum of the diagonal squares on the moving split axes. -/
def signMovingDiagonal (axis : L → I) (E : Finset L) : symmetricMatrices I :=
  ∑ q ∈ E, signDiagonalSquare (axis q)

theorem symmetricTraceDualEquiv_signMovingDiagonal (axis : L → I) (E : Finset L)
    (B : symmetricMatrices I) :
    symmetricTraceDualEquiv (signMovingDiagonal axis E) B = ∑ q ∈ E, B.val (axis q) (axis q) := by
  rw [signMovingDiagonal, map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro q _
  rw [symmetricTraceDualEquiv_apply, signDiagonalSquare, Matrix.trace_single_mul, one_smul]

/-- The trace-dual representative of the moving functional is the sum
of the degree-one squares used in the exterior multiplication. -/
theorem signDegreeOneMatrixEquiv_movingSquares (axis : L → I) (E : Finset L) :
    let u (i : I) := exteriorPower.ιMulti ℂ 1 (fun _ ↦ Pi.basisFun ℂ I i)
    signDegreeOneMatrixEquiv (∑ q ∈ E, u (axis q) ⊗ₜ[ℂ] u (axis q)) =
      (signMovingDiagonal axis E).val := by
  intro u
  rw [map_sum, signMovingDiagonal, Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [signDegreeOneMatrixEquiv_tmul]
  dsimp only [u, signDiagonalSquare]
  simp only [exteriorPower.oneEquiv_ιMulti, Pi.basisFun_apply,
    Matrix.single_eq_single_vecMulVec_single]

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

/-- On the negative noncompact summand of the minimal principal series,
the moving differential is the trace functional of the moving squares
with the native scalar. -/
theorem zeroMovingLineEvaluation_traceDual {r : ℕ} (E : Finset (Fin r))
    (B : symmetricMatrices (Fin r)) :
    zeroMovingLineEvaluation E ((originalNativeSymplecticMatrixCoordinates r).lie.symm
      (symplecticLower B)) =
      -Complex.I * symmetricTraceDualEquiv (signMovingDiagonal (fun i ↦ i) E) B := by
  rw [zeroMovingLineEvaluation_native_lower, symmetricTraceDualEquiv_signMovingDiagonal]

section Central

variable {r s j b : ℕ} (hs : 2 * s ≤ r) (hpos : 0 < s)
    (η : Fin r → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = r)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "G" => centralOriginalCartanGeometry s hs hpos η hη hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η

/-- For the ordinary parabolic of the prescribed central inducing
datum, the moving differential has the same trace-dual representative
in the native negative noncompact summand. -/
theorem centralMovingLineDirection_traceDual
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (E : Finset (centralOrdinaryLineIndices (n := r) s)) (B : symmetricMatrices (Fin r)) :
    centralMovingLineDirection hs hpos η hη hlen hform E
      (J.splitProjection ((originalNativeSymplecticMatrixCoordinates r).lie.symm (symplecticLower B))) =
    -symmetricTraceDualEquiv (signMovingDiagonal (signOrdinaryLineAxis s hs) E) B := by
  rw [centralMovingLineDirection_native_lower, symmetricTraceDualEquiv_signMovingDiagonal]

end Central

end ClassicalFPP.SectionFour
