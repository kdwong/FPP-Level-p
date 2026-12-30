import ClassicalFPP.SectionEightDualCentralizer

/-! A regular split element determines all the individual planes. -/
noncomputable section
open Matrix
open scoped Classical Matrix ComplexConjugate
namespace ClassicalFPP.SectionEight.Areas
set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 2600

variable {r δ : ℕ}
local notation "I" => Index r δ

/-- A scalar on each plane, extended by zero on the remaining line. -/
def onPlanes (δ : ℕ) (a : Fin r → ℂ) : Index r δ → ℂ :=
  Sum.elim (fun p ↦ a p.2) (fun _ ↦ 0)

theorem areas_square (y : Fin r → ℂ) :
    areas δ y * areas δ y = diagonal (onPlanes δ (fun i ↦ -(y i)^2)) := by
  have h : J * J = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J,Matrix.mul_apply,Fin.sum_univ_two]
  simp only [areas,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,
    ← blockDiagonal_mul,Matrix.smul_mul,Matrix.mul_smul,h,smul_smul]
  ext a b
  rcases a with ⟨a,i⟩|a <;> rcases b with ⟨b,j⟩|b <;>
    simp [onPlanes,diagonal_apply,blockDiagonal_apply,Matrix.one_apply,sq]
  split_ifs <;> simp_all

theorem diagonal_areas (y z : Fin r → ℂ) :
    diagonal (onPlanes δ z) * areas δ y = areas δ (fun i ↦ z i * y i) := by
  ext a b
  rw [diagonal_mul]
  rcases a with ⟨a,i⟩|a <;> rcases b with ⟨b,j⟩|b <;>
    simp [onPlanes,areas,blockDiagonal_apply]
  split <;> simp [mul_assoc]

/-- An intertwiner of one real alternating tensor commutes with its square. -/
theorem commutes_square {U : Matrix I I ℂ} (hu : Uᴴ * U = 1) (x : Fin r → ℝ)
    (hx : U * areas δ (fun i ↦ (x i : ℂ)) * Uᵀ = areas δ (fun i ↦ (x i : ℂ))) :
    Commute U (diagonal (onPlanes δ (fun i ↦ -((x i:ℂ)^2)))) := by
  let Y := areas δ (fun i ↦ (x i : ℂ))
  have ht : Uᵀ * contragredient U = 1 := by
    rw [contragredient,← transpose_mul,hu,transpose_one]
  have he : U * Y = Y * contragredient U := by
    change U * Y * Uᵀ = Y at hx
    conv_rhs => rw [← hx,Matrix.mul_assoc _ Uᵀ,ht,Matrix.mul_one]
  have hf : contragredient U * Y = Y * U := by
    simpa only [Y,contragredient_mul,contragredient_real_area,contragredient_twice]
      using congrArg contragredient he
  rw [← areas_square]
  change U * (Y * Y) = Y * Y * U
  rw [← Matrix.mul_assoc,he,Matrix.mul_assoc,hf,Matrix.mul_assoc]

private theorem commutes_refinement {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (a b : ι → ℂ) (ha : Commute U (diagonal a))
    (hab : ∀ i j, a i = a j → b i = b j) : Commute U (diagonal b) := by
  change U * diagonal b = diagonal b * U
  ext i j
  rw [mul_diagonal,diagonal_mul,mul_comm]
  by_cases h : U i j = 0
  · simp [h]
  have he := congrFun (congrFun ha.eq i) j
  rw [mul_diagonal,diagonal_mul,mul_comm] at he
  rw [hab j i (mul_right_cancel₀ h he)]

theorem commutes_onPlanes {U : Matrix I I ℂ} (hu : Uᴴ * U = 1) (x : Fin r → ℝ)
    (hp : ∀ i, 0 < x i) (hi : Function.Injective x)
    (hx : U * areas δ (fun i ↦ (x i : ℂ)) * Uᵀ = areas δ (fun i ↦ (x i : ℂ)))
    (z : Fin r → ℂ) : Commute U (diagonal (onPlanes δ z)) := by
  apply commutes_refinement U _ _ (commutes_square hu x hx)
  rintro (⟨a,i⟩|a) (⟨b,j⟩|b) he
  · change -((x i:ℂ)^2) = -((x j:ℂ)^2) at he
    have hs : x i ^ 2 = x j ^ 2 := by exact_mod_cast neg_injective he
    have heq : i = j := hi (by nlinarith [hp i,hp j])
    exact congrArg z heq
  · change -((x i:ℂ)^2) = 0 at he
    exact False.elim ((neg_ne_zero.mpr (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hp i).ne'))) he)
  · change 0 = -((x j:ℂ)^2) at he
    exact False.elim ((neg_ne_zero.mpr (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hp j).ne'))) he.symm)
  rfl

/-- The compact stabilizer of any one strictly positive tensor with
distinct coefficients fixes the entire split subspace pointwise. -/
theorem centralizes_iff_regular {U : Matrix I I ℂ} (hu : Uᴴ * U = 1) (x : Fin r → ℝ)
    (hp : ∀ i, 0 < x i) (hi : Function.Injective x) :
    Centralizes U ↔ U * areas δ (fun i ↦ (x i : ℂ)) * Uᵀ = areas δ (fun i ↦ (x i : ℂ)) := by
  refine ⟨fun h ↦ h x,fun hx y ↦ ?_⟩
  let z (i : Fin r) := (y i : ℂ) / x i
  have he : areas δ (fun i ↦ (y i : ℂ)) =
      diagonal (onPlanes δ z) * areas δ (fun i ↦ (x i : ℂ)) := by
    rw [diagonal_areas]
    exact congrArg (areas δ) (funext fun i ↦
      (div_mul_cancel₀ (y i:ℂ) (Complex.ofReal_ne_zero.mpr (hp i).ne')).symm)
  rw [he,← Matrix.mul_assoc,(commutes_onPlanes hu x hp hi hx z).eq,
    Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc U,hx]

end ClassicalFPP.SectionEight.Areas
