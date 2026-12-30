import SharedGK.Modules.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! The compact multiplicity space in Lemma 8.1. We write alternating
forms in the coordinates of the two-dimensional summands of the defining
space. The final summand has dimension zero or one. -/
noncomputable section
open Matrix
open scoped Classical Matrix ComplexConjugate
namespace ClassicalFPP.SectionEight.Areas
set_option autoImplicit false
set_option maxHeartbeats 600000

abbrev Index (r δ : ℕ) := (Fin 2 × Fin r) ⊕ Fin δ
abbrev Plane := Matrix (Fin 2) (Fin 2) ℂ

def J : Plane := !![0,1;-1,0]

theorem area_change (A : Plane) : Aᵀ * J * A = A.det • J := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two] <;> ring

variable {r δ : ℕ}
local notation "I" => Index r δ

def areas (δ : ℕ) (y : Fin r → ℂ) : Matrix (Index r δ) (Index r δ) ℂ :=
  fromBlocks (blockDiagonal fun i ↦ y i • J) 0 0 0

def blocks (A : Fin r → Plane) (z : Fin δ → ℂ) : Matrix I I ℂ :=
  fromBlocks (blockDiagonal A) 0 0 (diagonal z)

theorem skew (y : Fin r → ℂ) : (areas δ y)ᵀ = -areas δ y := by
  have he : Jᵀ = -J := by ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  simp only [areas,fromBlocks_transpose,transpose_zero,blockDiagonal_transpose,
    transpose_smul,he,smul_neg]
  ext i j
  rcases i with ⟨i,k⟩|i <;> rcases j with ⟨j,m⟩|j <;> simp [blockDiagonal_apply]
  split <;> simp

theorem transform (A : Fin r → Plane) (z : Fin δ → ℂ) (y : Fin r → ℂ) :
    (blocks A z)ᵀ * areas δ y * blocks A z = areas δ (fun i ↦ (A i).det * y i) := by
  simp only [blocks,areas,fromBlocks_transpose,transpose_zero,blockDiagonal_transpose,
    fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,← blockDiagonal_mul]
  congr 2
  funext i
  rw [Matrix.mul_smul,Matrix.smul_mul,area_change,smul_smul,mul_comm]

theorem coeff (y : Fin r → ℂ) (i : Fin r) :
    areas δ y (.inl (0,i)) (.inl (1,i)) = y i := by
  simp [areas,blockDiagonal_apply,J]

theorem injective (r δ : ℕ) : Function.Injective (areas (r := r) δ) := by
  intro y z e
  funext i
  rw [← coeff (δ := δ) y i,e,coeff]

/-- The scalar element which is minus the identity on the indicated plane. -/
def sign (k : Fin r) : Index r δ → ℂ :=
  Sum.elim (fun i ↦ if i.2 = k then -1 else 1) (fun _ ↦ 1)

def central (k : Fin r) (i : Fin r) : Plane := if i = k then -1 else 1

theorem central_special (k i : Fin r) :
    (central k i)ᴴ * central k i = 1 ∧ (central k i).det = 1 := by
  by_cases h : i = k <;> simp [central,h,Matrix.det_neg]

theorem central_eq (k : Fin r) :
    blocks (central k) (fun _ : Fin δ ↦ 1) = diagonal (sign k) := by
  ext i j
  rcases i with ⟨i,b⟩|i <;> rcases j with ⟨j,d⟩|j <;>
    simp [blocks,sign,central,blockDiagonal_apply,diagonal_apply,Matrix.one_apply]
  split_ifs <;> simp_all [Matrix.one_apply]

/-- Invariance under the independent central involutions already removes
every coefficient between different summands. -/
theorem support {B : Matrix I I ℂ} (h : ∀ k : Fin r, diagonal (sign k) * B * diagonal (sign k) = B)
    (k : Fin r) (i j : I) (hi : sign k i = -1) (hj : sign k j = 1) : B i j = 0 := by
  have he := congrFun (congrFun (h k) i) j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,hi,hj] at he
  linear_combination (-1/2 : ℂ) * he

theorem diagonal_zero {B : Matrix I I ℂ} (hb : Bᵀ = -B) (i : I) : B i i = 0 := by
  have he : B i i = -B i i := congrFun (congrFun hb i) i
  linear_combination (1/2 : ℂ) * he

theorem of_central (hδ : δ ≤ 1) {B : Matrix I I ℂ}
    (hb : Bᵀ = -B) (h : ∀ k : Fin r, diagonal (sign k) * B * diagonal (sign k) = B) :
    B = areas δ (fun i ↦ B (.inl (0,i)) (.inl (1,i))) := by
  have alt (i j : I) : B i j = - B j i := congrFun (congrFun hb j) i
  ext i j
  rcases i with ⟨i,k⟩|i <;> rcases j with ⟨j,m⟩|j
  · by_cases hkm : k = m
    · subst m
      fin_cases i <;> fin_cases j <;> simp [areas,blockDiagonal_apply,J,diagonal_zero hb]
      exact alt _ _
    rw [support h k _ _ (by simp [sign]) (by simp [sign,Ne.symm hkm])]
    simp [areas,blockDiagonal_apply,hkm]
  · rw [support h k _ _ (by simp [sign]) (by simp [sign])]
    rfl
  · rw [alt,support h m _ _ (by simp [sign]) (by simp [sign]),neg_zero]
    rfl
  · have e : i = j := Fin.ext (by omega)
    rw [e,diagonal_zero hb]
    rfl

/-- The alternating forms fixed by the compact product of special unitary
planes and the possible last circle are exactly the linear combinations
of the plane area forms. -/
theorem fixed_iff (hδ : δ ≤ 1) (B : Matrix I I ℂ) :
    (Bᵀ = -B ∧ ∀ (A : Fin r → Plane) (z : Fin δ → ℂ),
      (∀ i, (A i)ᴴ * A i = 1 ∧ (A i).det = 1) → (∀ j, conj (z j) * z j = 1) →
      (blocks A z)ᵀ * B * blocks A z = B) ↔ ∃! y, B = areas δ y := by
  constructor
  · rintro ⟨hb,h⟩
    have hm (k : Fin r) : diagonal (sign k) * B * diagonal (sign k) = B := by
      have e := h (central k) (fun _ ↦ 1) (central_special k) (fun _ ↦ by simp)
      rwa [central_eq,diagonal_transpose] at e
    have he := of_central hδ hb hm
    exact ⟨_,he,fun y hy ↦ injective r δ (hy.symm.trans he)⟩
  rintro ⟨y,rfl,_⟩
  refine ⟨skew y,fun A z hA _ ↦ ?_⟩
  rw [transform]
  exact congrArg (areas δ) (funext fun i ↦ by rw [(hA i).2,one_mul])

end ClassicalFPP.SectionEight.Areas
