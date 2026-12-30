import AlgebraicFPP.OrthogonalFrame

/-! The compact ideal on the larger summand of the zero eigenspace. -/

noncomputable section
open Matrix
open scoped Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 690000
set_option maxRecDepth 2600

namespace ClassicalFPP.OrthogonalReflection.Frame
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N I J : Type} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] (A : Frame N I J)

local notation "D" => A.form.map (algebraMap ℝ ℂ)
local notation "T" => A.grading.map (algebraMap ℝ ℂ)

/-- The image of an endomorphism lies in the positive definite
summand of the kernel of the grading. -/
def Supported (X : Matrix N N ℂ) : Prop :=
  (D) * X = X ∧ (T) * X = 0

theorem rotation_supported (Y : Matrix I I ℝ) :
    A.Supported ((A.rotation Y).map (algebraMap ℝ ℂ)) := by
  constructor
  · rw [← Matrix.map_mul,(A.rotation_form Y).2]
  rw [← Matrix.map_mul,(A.rotation_grading Y).2]
  ext i j
  simp

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] (d : L →ₗ⁅ℂ⁆ Matrix N N ℂ)
  (hD : ∀ X, (A.form.map (algebraMap ℝ ℂ)) * d X = d X * (A.form.map (algebraMap ℝ ℂ)))
  (hT : ∀ X, (A.grading.map (algebraMap ℝ ℂ)) * d X = d X * (A.grading.map (algebraMap ℝ ℂ)))

/-- Endomorphisms with the specified image form an ideal in every
Lie algebra commuting with the grading and the signature involution. -/
def compactIdeal (hD : ∀ X, (D) * d X = d X * (D)) (hT : ∀ X, (T) * d X = d X * (T)) :
    LieIdeal ℂ L where
  carrier := {X | A.Supported (d X)}
  zero_mem' := by
    change A.Supported (d 0)
    rw [map_zero]
    exact ⟨Matrix.mul_zero _,Matrix.mul_zero _⟩
  add_mem' := by
    intro X Y hX hY
    change A.Supported (d X) at hX
    change A.Supported (d Y) at hY
    change A.Supported (d (X + Y))
    rw [map_add]
    exact ⟨by rw [Matrix.mul_add,hX.1,hY.1],by rw [Matrix.mul_add,hX.2,hY.2,add_zero]⟩
  smul_mem' := by
    intro c X hX
    change A.Supported (d X) at hX
    change A.Supported (d (c • X))
    rw [map_smul]
    exact ⟨by rw [Matrix.mul_smul,hX.1],by rw [Matrix.mul_smul,hX.2,smul_zero]⟩
  lie_mem := by
    intro X Y hY
    change A.Supported (d Y) at hY
    change A.Supported (d ⁅X,Y⁆)
    rw [LieHom.map_lie,Ring.lie_def]
    constructor
    · rw [Matrix.mul_sub,← Matrix.mul_assoc,hD,Matrix.mul_assoc,hY.1,
        ← Matrix.mul_assoc (D),hY.1]
    rw [Matrix.mul_sub,← Matrix.mul_assoc,hT,Matrix.mul_assoc,hY.2,
      ← Matrix.mul_assoc (T),hY.2,Matrix.mul_zero,Matrix.zero_mul,sub_zero]

theorem mem_compactIdeal (X : L) :
    X ∈ A.compactIdeal d hD hT ↔ A.Supported (d X) := Iff.rfl

end ClassicalFPP.OrthogonalReflection.Frame
