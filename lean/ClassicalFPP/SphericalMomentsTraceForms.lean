import ClassicalFPP.SphericalMomentsCoordinates

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SphericalMoments

open Matrix
variable {T : Type*} [Fintype T] [DecidableEq T]
local notation "Mat" => Matrix T T ℂ
local notation "Big" => Matrix (T ⊕ T) (T ⊕ T) ℂ

/-- A normalized trace on the second diagonal block. -/
def second : Module.Dual ℂ (Big) where
  toFun X := Matrix.trace X.toBlocks₂₂ / (Fintype.card T : ℂ)
  map_add' X Y := by
    change Matrix.trace (X.toBlocks₂₂ + Y.toBlocks₂₂) / _ = _
    rw [Matrix.trace_add,add_div]
  map_smul' z X := by
    change Matrix.trace (z • X.toBlocks₂₂) / _ = z * _
    rw [Matrix.trace_smul,smul_eq_mul,mul_div_assoc]

/-- The lower off-diagonal coordinate is linear in the orbit vector. -/
def lowerForm (E : Mat) : Module.Dual ℂ (Big) where
  toFun := lower E
  map_add' X Y := by
    change -2 * Matrix.trace (E * (X.toBlocks₂₁ + Y.toBlocks₂₁)) / _ = _
    rw [Matrix.mul_add,Matrix.trace_add,mul_add,add_div] <;> rfl
  map_smul' z X := by
    change -2 * Matrix.trace (E * (z • X.toBlocks₂₁)) / _ = z * lower E X
    rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
    unfold lower
    ring

variable [Nonempty T]

def heightForm : Module.Dual ℂ (Big) where
  toFun := height
  map_add' X Y := by
    change Matrix.trace (X.toBlocks₁₁ + Y.toBlocks₁₁) / _ = _
    rw [Matrix.trace_add,add_div] <;> rfl
  map_smul' z X := by
    change Matrix.trace (z • X.toBlocks₁₁) / _ = z * height X
    rw [Matrix.trace_smul,smul_eq_mul,mul_div_assoc] <;> rfl

def transverseForm (E : Mat) : Module.Dual ℂ (Big) where
  toFun := transverse E
  map_add' X Y := by
    change Matrix.trace (E * (X.toBlocks₂₁ + Y.toBlocks₂₁)) / _ = _
    rw [Matrix.mul_add,Matrix.trace_add,add_div] <;> rfl
  map_smul' z X := by
    change Matrix.trace (E * (z • X.toBlocks₂₁)) / _ = z * transverse E X
    rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,mul_div_assoc] <;> rfl

end ClassicalFPP.SphericalMoments
