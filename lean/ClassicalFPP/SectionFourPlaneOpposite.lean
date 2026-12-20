import ClassicalFPP.SectionFourPlaneDerived

/-! The actual opposite parabolic and its half-trace normalization. -/

noncomputable section
open scoped Matrix

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

def negativeTransposeLieEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ ≃ₗ⁅ℂ⁆ Matrix (Fin n) (Fin n) ℂ where
  toFun X := -X.transpose
  invFun X := -X.transpose
  left_inv X := by simp
  right_inv X := by simp
  map_add' X Y := by simp; abel
  map_smul' c X := by simp
  map_lie' {X Y} := by
    change -(X * Y - Y * X).transpose =
      (-X.transpose) * (-Y.transpose) - (-Y.transpose) * (-X.transpose)
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, neg_mul, mul_neg, neg_neg]
    abel

@[simp] theorem negativeTransposeLieEquiv_apply (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    negativeTransposeLieEquiv n X = -X.transpose := rfl

/-- The stabilizer of the first two coordinate directions. -/
def oppositePlaneParabolic : LieSubalgebra ℂ Mat :=
  planeParabolic.comap (negativeTransposeLieEquiv 3).toLieHom

theorem mem_oppositePlaneParabolic_iff (X : Mat) :
    X ∈ oppositePlaneParabolic ↔ X 2 0 = 0 ∧ X 2 1 = 0 := by
  change (-(X.transpose)) 0 2 = 0 ∧ (-(X.transpose)) 1 2 = 0 ↔ _
  simp

def oppositeToOriginal : oppositePlaneParabolic →ₗ⁅ℂ⁆ planeParabolic where
  toFun X := ⟨negativeTransposeLieEquiv 3 X.val, X.property⟩
  map_add' X Y := Subtype.ext (map_add (negativeTransposeLieEquiv 3) X.val Y.val)
  map_smul' c X := Subtype.ext (map_smul (negativeTransposeLieEquiv 3) c X.val)
  map_lie' {X Y} := Subtype.ext ((negativeTransposeLieEquiv 3).map_lie X.val Y.val)

def oppositePlaneBlock : oppositePlaneParabolic →ₗ⁅ℂ⁆ Matrix (Fin 2) (Fin 2) ℂ :=
  (negativeTransposeLieEquiv 2).toLieHom.comp (planeBlock.comp oppositeToOriginal)

theorem oppositePlaneBlock_apply (X : oppositePlaneParabolic) :
    oppositePlaneBlock X = X.val.submatrix Fin.castSucc Fin.castSucc := by
  ext i j
  simp [oppositePlaneBlock, oppositeToOriginal,
    planeBlock, Matrix.submatrix]

def oppositePlaneLine : oppositePlaneParabolic →ₗ[ℂ] ℂ :=
  -(planeLine.comp oppositeToOriginal.toLinearMap)

def oppositePlaneDeterminantCharacter : oppositePlaneParabolic →ₗ[ℂ] ℂ :=
  -(planeDeterminantCharacter.comp oppositeToOriginal.toLinearMap)

theorem oppositePlaneLine_lie (X Y : oppositePlaneParabolic) :
    oppositePlaneLine ⁅X, Y⁆ = 0 := by
  change -(planeLine (oppositeToOriginal ⁅X, Y⁆)) = 0
  rw [oppositeToOriginal.map_lie, planeLine_lie, neg_zero]

theorem oppositePlaneDeterminantCharacter_lie (X Y : oppositePlaneParabolic) :
    oppositePlaneDeterminantCharacter ⁅X, Y⁆ = 0 := by
  change -(planeDeterminantCharacter (oppositeToOriginal ⁅X, Y⁆)) = 0
  rw [oppositeToOriginal.map_lie, planeDeterminantCharacter_lie, neg_zero]

def oppositePlaneNilradicalAdjoint :
    oppositePlaneParabolic →ₗ⁅ℂ⁆ Module.End ℂ (Fin 2 → ℂ) :=
  planeNilradicalAdjoint.comp oppositeToOriginal

def oppositeNilradicalMap : (Fin 2 → ℂ) →ₗ[ℂ] Mat :=
  -(negativeTransposeLieEquiv 3).toLinearMap.comp nilradicalMap

theorem oppositeNilradicalMap_matrix (u : Fin 2 → ℂ) :
    oppositeNilradicalMap u = !![0, 0, u 0; 0, 0, u 1; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oppositeNilradicalMap, nilradicalMap]

theorem oppositeNilradicalMap_injective : Function.Injective oppositeNilradicalMap := by
  intro u v huv
  apply nilradicalMap_injective
  apply (negativeTransposeLieEquiv 3).injective
  exact neg_injective huv

/-- The transported action is the actual commutator action on the
upper nilradical spanned by `E₀₂,E₁₂`. -/
theorem oppositePlaneNilradicalAdjoint_intertwines (X : oppositePlaneParabolic) (u : Fin 2 → ℂ) :
    X.val * oppositeNilradicalMap u - oppositeNilradicalMap u * X.val =
      oppositeNilradicalMap (oppositePlaneNilradicalAdjoint X u) := by
  have hX := (mem_oppositePlaneParabolic_iff X.val).mp X.property
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oppositeNilradicalMap, oppositePlaneNilradicalAdjoint, oppositeToOriginal,
      planeNilradicalAdjoint, nilradicalAction, nilradicalMap,
      Matrix.toLin'_apply, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_succ, hX.1, hX.2] <;> ring

theorem compactPart_transpose (Y : Mat) : (compactPart Y).transpose = -compactPart Y := by
  simp only [compactPart, Matrix.transpose_sub, Matrix.transpose_smul, rotation_transpose]
  module

def oppositePlaneParabolicPart (Y : symmetricTracefree) : oppositePlaneParabolic :=
  ⟨Y.val - compactPart Y.val, (mem_oppositePlaneParabolic_iff _).mpr (by
    constructor <;>
      simp [compactPart, rotation, Matrix.single, Fin.ext_iff,
        Y.property.1.apply 0 2, Y.property.1.apply 1 2])⟩

theorem oppositeToOriginal_part (Y : symmetricTracefree) :
    oppositeToOriginal (oppositePlaneParabolicPart Y) = -planeParabolicPart Y := by
  apply Subtype.ext
  change -((Y.val - compactPart Y.val).transpose) = -(Y.val + compactPart Y.val)
  rw [Matrix.transpose_sub, Y.property.1, compactPart_transpose, sub_neg_eq_add]

theorem oppositePlaneParabolicPart_block (Y : symmetricTracefree) :
    oppositePlaneBlock (oppositePlaneParabolicPart Y) =
      !![Y.val 0 0, Y.val 0 1; Y.val 1 0, Y.val 1 1] := by
  rw [oppositePlaneBlock_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oppositePlaneParabolicPart, compactPart, rotation, Matrix.single,
      Matrix.submatrix, Fin.ext_iff]

theorem oppositePlaneParabolicPart_line (Y : symmetricTracefree) :
    oppositePlaneLine (oppositePlaneParabolicPart Y) = Y.val 2 2 := by
  change -(planeLine (oppositeToOriginal (oppositePlaneParabolicPart Y))) = _
  rw [oppositeToOriginal_part, map_neg, planeParabolicPart_line, neg_neg]

theorem oppositePlaneParabolicPart_determinant (Y : symmetricTracefree) :
    oppositePlaneDeterminantCharacter (oppositePlaneParabolicPart Y) = -Y.val 2 2 := by
  change -(planeDeterminantCharacter (oppositeToOriginal (oppositePlaneParabolicPart Y))) = _
  rw [oppositeToOriginal_part, map_neg, planeParabolicPart_determinant, neg_neg]

theorem oppositePlaneParabolicPart_halfTrace (Y : symmetricTracefree) :
    parabolicHalfTrace oppositePlaneNilradicalAdjoint (oppositePlaneParabolicPart Y) =
      -(3 / 2 : ℂ) * Y.val 2 2 := by
  change parabolicHalfTrace planeNilradicalAdjoint
    (oppositeToOriginal (oppositePlaneParabolicPart Y)) = _
  rw [oppositeToOriginal_part, map_neg, planeParabolicPart_halfTrace]
  ring

variable {D : Type*} [AddCommGroup D] [Module ℂ D]

def normalizedOppositePlaneInducingAction
    (σ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ D) (x t : ℂ) :
    oppositePlaneParabolic →ₗ⁅ℂ⁆ Module.End ℂ D :=
  normalizedInducingAction (σ.comp oppositePlaneBlock) oppositePlaneNilradicalAdjoint
    (t • oppositePlaneDeterminantCharacter + x • oppositePlaneLine) (by
      intro X Y
      simp [oppositePlaneDeterminantCharacter_lie, oppositePlaneLine_lie])

theorem normalizedOppositePlaneInducingAction_part
    (σ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ D) (x t : ℂ)
    (Y : symmetricTracefree) (w : D) :
    normalizedOppositePlaneInducingAction σ x t (oppositePlaneParabolicPart Y) w =
      σ !![Y.val 0 0, Y.val 0 1; Y.val 1 0, Y.val 1 1] w +
        ((x - t - 3 / 2) * Y.val 2 2) • w := by
  change σ (oppositePlaneBlock (oppositePlaneParabolicPart Y)) w +
    (t * oppositePlaneDeterminantCharacter (oppositePlaneParabolicPart Y) +
      x * oppositePlaneLine (oppositePlaneParabolicPart Y) +
      parabolicHalfTrace oppositePlaneNilradicalAdjoint (oppositePlaneParabolicPart Y)) • w = _
  rw [oppositePlaneParabolicPart_block, oppositePlaneParabolicPart_determinant,
    oppositePlaneParabolicPart_line, oppositePlaneParabolicPart_halfTrace]
  module

end ClassicalFPP.SectionFour.RealPlane
