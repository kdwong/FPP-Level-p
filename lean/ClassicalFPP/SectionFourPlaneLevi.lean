import ClassicalFPP.SectionFourPlaneSource
import ClassicalFPP.SectionFourPlaneParabolic

/-! Compact-normalized sl2 coordinates in the actual derived plane algebra. -/

noncomputable section
open scoped Matrix TensorProduct

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

abbrev planeLie := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ

def planeH : planeLie :=
  ⟨!![0, -Complex.I; Complex.I, 0], by
    change Matrix.trace (!![0, -Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) = 0
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_succ]⟩

def planeE : planeLie :=
  ⟨!![1 / 2, Complex.I / 2; Complex.I / 2, -1 / 2], by
    change Matrix.trace (!![1 / 2, Complex.I / 2; Complex.I / 2, -1 / 2] :
      Matrix (Fin 2) (Fin 2) ℂ) = 0
    norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_succ]⟩

def planeF : planeLie :=
  ⟨!![1 / 2, -Complex.I / 2; -Complex.I / 2, -1 / 2], by
    change Matrix.trace (!![1 / 2, -Complex.I / 2; -Complex.I / 2, -1 / 2] :
      Matrix (Fin 2) (Fin 2) ℂ) = 0
    norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_succ]⟩

theorem plane_sl2 : IsSl2Triple planeH planeE planeF := by
  constructor
  · intro hz
    have he := congrArg (fun X : planeLie ↦ X.val 0 1) hz
    norm_num [planeH] at he
  all_goals
    apply Subtype.ext
    simp only [LieSubalgebra.coe_bracket, planeH, planeE, planeF, Ring.lie_def, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Complex.I_sq] <;> ring_nf <;> norm_num [Complex.I_sq]

theorem plane_sl2_spans : plane_sl2.toLieSubalgebra ℂ = ⊤ := by
  apply top_unique
  intro X _
  have ht : X.val 0 0 + X.val 1 1 = 0 := by
    have h := X.property
    change Matrix.trace X.val = 0 at h
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_succ] using h
  have hd : X.val 1 1 = -X.val 0 0 := by linear_combination ht
  apply IsSl2Triple.mem_toLieSubalgebra_iff.mpr
  refine ⟨X.val 0 0 - Complex.I * (X.val 0 1 + X.val 1 0) / 2,
    X.val 0 0 + Complex.I * (X.val 0 1 + X.val 1 0) / 2,
    Complex.I * (X.val 0 1 - X.val 1 0) / 2, ?_⟩
  rw [plane_sl2.lie_e_f]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeH, planeE, planeF, hd] <;> ring_nf <;> norm_num [Complex.I_sq]

/-- The traceless projection from the full plane algebra. -/
def planeTracelessProjection : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ planeLie where
  toFun X :=
    ⟨!![(X 0 0 - X 1 1) / 2, X 0 1; X 1 0, (X 1 1 - X 0 0) / 2], by
      change Matrix.trace (!![(X 0 0 - X 1 1) / 2, X 0 1; X 1 0, (X 1 1 - X 0 0) / 2] :
        Matrix (Fin 2) (Fin 2) ℂ) = 0
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_succ]
      ring⟩
  map_add' X Y := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c X := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_lie' {X Y} := by
    apply Subtype.ext
    change !![((X * Y - Y * X) 0 0 - (X * Y - Y * X) 1 1) / 2,
      (X * Y - Y * X) 0 1; (X * Y - Y * X) 1 0,
      ((X * Y - Y * X) 1 1 - (X * Y - Y * X) 0 0) / 2] = _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

def symmetricPlaneBlock : symmetricTracefree →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun Y := !![Y.val 0 0, Y.val 0 1; Y.val 1 0, Y.val 1 1]
  map_add' Y Z := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_smul' c Y := by ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The traceless part of the original symmetric plane block. -/
def planeSymmetricPart : symmetricTracefree →ₗ[ℂ] planeLie :=
  planeTracelessProjection.toLinearMap.comp symmetricPlaneBlock

def planePositiveCoefficient (Y : symmetricTracefree) : ℂ :=
  (Y.val 0 0 - Y.val 1 1) / 2 - Complex.I * Y.val 0 1

def planeNegativeCoefficient (Y : symmetricTracefree) : ℂ :=
  (Y.val 0 0 - Y.val 1 1) / 2 + Complex.I * Y.val 0 1

theorem planeSymmetricPart_eq_roots (Y : symmetricTracefree) :
    planeSymmetricPart Y = planePositiveCoefficient Y • planeE + planeNegativeCoefficient Y • planeF := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeSymmetricPart, symmetricPlaneBlock, planeTracelessProjection, planePositiveCoefficient,
      planeNegativeCoefficient, planeE, planeF, Y.property.1.apply 0 1] <;>
      ring_nf <;> norm_num [Complex.I_sq]

theorem planeSymmetricPart_cartan (Y : symmetricTracefree) :
    planeSymmetricPart ⁅cartanH, Y⁆ = (2 : ℂ) • ⁅planeH, planeSymmetricPart Y⁆ := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeSymmetricPart, symmetricPlaneBlock, planeTracelessProjection, source_lie_val, cartanH_matrix,
      planeH, Ring.lie_def, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_succ] <;> ring

/-- The inclusion of traceless matrices splits the projection. -/
theorem planeTracelessProjection_val (X : planeLie) : planeTracelessProjection X.val = X := by
  have ht : X.val 0 0 + X.val 1 1 = 0 := by
    have h : Matrix.trace X.val = 0 := X.property
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_succ] using h
  have hd : X.val 1 1 = -X.val 0 0 := by linear_combination ht
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeTracelessProjection, hd] <;> ring

variable {D : Type*} [AddCommGroup D] [Module ℂ D]
  [LieRingModule planeLie D] [LieModule ℂ planeLie D]

/-- The weight k occurs, and every integral weight of smaller absolute value is absent. -/
def HasLowestPlaneCircleWeight (k : ℕ) : Prop :=
  (∃ vp : D, vp ≠ 0 ∧ ⁅planeH, vp⁆ = (k : ℂ) • vp) ∧
    ∀ (a : ℤ), -(k : ℤ) < a → a < (k : ℤ) →
      ∀ d : D, ⁅planeH, d⁆ = (a : ℂ) • d → d = 0

/-- The canonical extension with zero infinitesimal central character. -/
def planeUntwistedAction : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ D :=
  (LieModule.toEnd ℂ planeLie D).comp planeTracelessProjection

theorem planeUntwistedAction_part (Y : symmetricTracefree) (w : D) :
    planeUntwistedAction !![Y.val 0 0, Y.val 0 1; Y.val 1 0, Y.val 1 1] w =
      ⁅planeSymmetricPart Y, w⁆ := rfl

end ClassicalFPP.SectionFour.RealPlane
