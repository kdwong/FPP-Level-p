import ClassicalFPP.SectionFourPlaneNormalization
import ClassicalFPP.ParabolicNormalization

/-! The actual parabolic and its normalized inducing action in Lemma 4.9. -/

noncomputable section
open scoped Matrix

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The stabilizer of the last coordinate line in `gl₃`. -/
def planeParabolic : LieSubalgebra ℂ Mat where
  carrier := {X | X 0 2 = 0 ∧ X 1 2 = 0}
  zero_mem' := by simp
  add_mem' := by intro X Y hX hY; simp [hX.1, hX.2, hY.1, hY.2]
  smul_mem' := by intro c X hX; simp [hX.1, hX.2]
  lie_mem' := by
    intro X Y hX hY
    constructor <;>
      simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_succ, hX.1, hX.2, hY.1, hY.2]

def planeBlock : planeParabolic →ₗ⁅ℂ⁆ Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := X.val.submatrix Fin.castSucc Fin.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {X Y} := by
    change (X.val * Y.val - Y.val * X.val).submatrix Fin.castSucc Fin.castSucc =
      X.val.submatrix Fin.castSucc Fin.castSucc * Y.val.submatrix Fin.castSucc Fin.castSucc -
        Y.val.submatrix Fin.castSucc Fin.castSucc * X.val.submatrix Fin.castSucc Fin.castSucc
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.submatrix, Matrix.mul_apply, Fin.sum_univ_succ,
        X.property.1, X.property.2, Y.property.1, Y.property.2]

def planeLine : planeParabolic →ₗ[ℂ] ℂ where
  toFun X := X.val 2 2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem planeLine_lie (X Y : planeParabolic) : planeLine ⁅X, Y⁆ = 0 := by
  change (X.val * Y.val - Y.val * X.val) 2 2 = 0
  simp [Matrix.mul_apply, Fin.sum_univ_succ, X.property.1, X.property.2,
    Y.property.1, Y.property.2, mul_comm]

/-- The differential of the determinant character on the plane. -/
def planeDeterminantCharacter : planeParabolic →ₗ[ℂ] ℂ where
  toFun X := X.val 0 0 + X.val 1 1
  map_add' X Y := by simp; abel
  map_smul' c X := by simp [mul_add]

theorem planeDeterminantCharacter_lie (X Y : planeParabolic) :
    planeDeterminantCharacter ⁅X, Y⁆ = 0 := by
  change (X.val * Y.val - Y.val * X.val) 0 0 +
    (X.val * Y.val - Y.val * X.val) 1 1 = 0
  simp [Matrix.mul_apply, Fin.sum_univ_succ, X.property.1, X.property.2,
    Y.property.1, Y.property.2]
  ring

/-- The adjoint action of the parabolic on its two-dimensional nilradical. -/
def planeNilradicalAdjoint : planeParabolic →ₗ⁅ℂ⁆ Module.End ℂ (Fin 2 → ℂ) where
  toFun X := nilradicalAction X.val
  map_add' X Y := by
    apply LinearMap.ext
    intro u
    funext i
    fin_cases i <;>
      simp [nilradicalAction, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  map_smul' c X := by
    apply LinearMap.ext
    intro u
    funext i
    fin_cases i <;>
      simp [nilradicalAction, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  map_lie' {X Y} := by
    apply LinearMap.ext
    intro u
    change nilradicalAction (X.val * Y.val - Y.val * X.val) u =
      nilradicalAction X.val (nilradicalAction Y.val u) -
        nilradicalAction Y.val (nilradicalAction X.val u)
    funext i
    fin_cases i <;>
      simp [nilradicalAction, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_succ, X.property.1, X.property.2, Y.property.1, Y.property.2] <;> ring

theorem planeNilradicalAdjoint_intertwines (X : planeParabolic) (u : Fin 2 → ℂ) :
    X.val * nilradicalMap u - nilradicalMap u * X.val =
      nilradicalMap (planeNilradicalAdjoint X u) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nilradicalMap, planeNilradicalAdjoint, nilradicalAction, Matrix.toLin'_apply,
      Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_succ,
      X.property.1, X.property.2] <;> ring

/-- The parabolic part of a traceless symmetric matrix. -/
def planeParabolicPart (Y : symmetricTracefree) : planeParabolic :=
  ⟨Y.val + compactPart Y.val, by
    constructor <;> simp [compactPart, rotation, Matrix.single, Fin.ext_iff]⟩

theorem planeParabolicPart_block (Y : symmetricTracefree) :
    planeBlock (planeParabolicPart Y) = !![Y.val 0 0, Y.val 0 1; Y.val 1 0, Y.val 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeBlock, planeParabolicPart, compactPart, rotation, Matrix.single,
      Matrix.submatrix, Fin.ext_iff]

theorem planeParabolicPart_line (Y : symmetricTracefree) :
    planeLine (planeParabolicPart Y) = Y.val 2 2 := by
  simp [planeLine, planeParabolicPart, compactPart, rotation, Matrix.single, Fin.ext_iff]

theorem planeParabolicPart_determinant (Y : symmetricTracefree) :
    planeDeterminantCharacter (planeParabolicPart Y) = -Y.val 2 2 := by
  have h : Y.val 0 0 + Y.val 1 1 + Y.val 2 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_succ, add_assoc] using Y.property.2
  change (Y.val + compactPart Y.val) 0 0 + (Y.val + compactPart Y.val) 1 1 = _
  simp [compactPart, rotation, Matrix.single, Fin.ext_iff]
  linear_combination h

theorem planeParabolicPart_halfTrace (Y : symmetricTracefree) :
    parabolicHalfTrace planeNilradicalAdjoint (planeParabolicPart Y) = (3 / 2 : ℂ) * Y.val 2 2 := by
  have h := nilradical_halfTrace Y.val Y.property.2
  rw [nilradicalAction_trace] at h
  change (1 / 2 : ℂ) * LinearMap.trace ℂ (Fin 2 → ℂ)
    (nilradicalAction (planeParabolicPart Y).val) = _
  rw [nilradicalAction_trace]
  simpa [planeParabolicPart, compactPart, rotation, Matrix.single, Fin.ext_iff] using h

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Normalized inflation from the plane, twisted by its determinant
and by the character on the remaining real line. -/
def normalizedPlaneInducingAction
    (σ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ E) (x t : ℂ) :
    planeParabolic →ₗ⁅ℂ⁆ Module.End ℂ E :=
  normalizedInducingAction (σ.comp planeBlock) planeNilradicalAdjoint
    (t • planeDeterminantCharacter + x • planeLine) (by
      intro X Y
      simp [planeDeterminantCharacter_lie, planeLine_lie])

theorem normalizedPlaneInducingAction_part
    (σ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ E) (x t : ℂ)
    (Y : symmetricTracefree) (w : E) :
    normalizedPlaneInducingAction σ x t (planeParabolicPart Y) w =
      σ !![Y.val 0 0, Y.val 0 1; Y.val 1 0, Y.val 1 1] w +
        ((x - t + 3 / 2) * Y.val 2 2) • w := by
  change σ (planeBlock (planeParabolicPart Y)) w +
    (t * planeDeterminantCharacter (planeParabolicPart Y) +
      x * planeLine (planeParabolicPart Y) +
      parabolicHalfTrace planeNilradicalAdjoint (planeParabolicPart Y)) • w = _
  rw [planeParabolicPart_block, planeParabolicPart_determinant,
    planeParabolicPart_line, planeParabolicPart_halfTrace]
  module

end ClassicalFPP.SectionFour.RealPlane
