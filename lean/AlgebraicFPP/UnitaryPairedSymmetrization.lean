import AlgebraicFPP.UnitaryPairedTrace
import AlgebraicFPP.UnitaryCompactUpper

/-! The compact projection of matrix units on a balanced block. -/
noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 510000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryDeterminant
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ} (d : UnitaryBlockDatum p q) (o : Fin (p+q) ≃ d.SplitSlot)
  (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "m" => (d.block k).topSize + (d.block k).bottomSize
local notation "I" => Fin (p+q)
local notation "G" => d.splitGram o
local notation "a₀" => paired d o k
local notation "M" => UnitaryMatrixLie p q

/-- The involution on the complexified compact pair is conjugation
by the split Hermitian matrix. Its fixed part is obtained by adding
the involute and dividing by two. -/
def symmetrize : M →ₗ[ℂ] M where
  toFun X := X + (G) * X * (G)
  map_add' X Y := by rw [mul_add,add_mul]; abel
  map_smul' c X := by dsimp; rw [mul_smul_comm,smul_mul_assoc,smul_add]

theorem symmetrize_single (x y : I) (hx : d.mirror o x ≠ x) (hy : d.mirror o y ≠ y) :
    symmetrize d o (Matrix.single x y 1) =
      Matrix.single x y 1 + Matrix.single (d.mirror o x) (d.mirror o y) 1 := by
  change Matrix.single x y 1 + (G) * Matrix.single x y 1 * (G) = _
  congr 1
  rw [Matrix.single_eq_single_vecMulVec_single,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
    (gram_basis d o x hx).1,(gram_basis d o y hy).2,Matrix.single_eq_single_vecMulVec_single]

theorem symmetrize_balanced (hb : (d.block k).topSize = (d.block k).bottomSize)
    {s : ℂ} (hs : s*s = 1) (W : Submodule ℂ (M))
    (h₁ : ∀ i j, (a₀).unit s s i j ∈ W) (h₂ : ∀ i j, (a₀).unit (-s) (-s) i j ∈ W)
    (x y : I) (hx : (o x).1 = k) (hy : (o y).1 = k) :
    symmetrize d o (Matrix.single x y 1) ∈ W := by
  have e (z : I) (hz : (o z).1 = k) : d.mirror o z ≠ z := by
    obtain ⟨i,rfl|rfl⟩ := paired_exhaust d o k hb z hz
    · rw [mirror_first]; exact ((a₀).separate i i).symm
    rw [mirror_last]; exact (a₀).separate i i
  rw [symmetrize_single d o x y (e x hx) (e y hy)]
  obtain ⟨i,hx⟩ := paired_exhaust d o k hb x hx
  obtain ⟨j,hy⟩ := paired_exhaust d o k hb y hy
  have h₃ := W.add_mem (h₁ i j) (h₂ i j)
  have h₄ := W.smul_mem s (W.sub_mem (h₁ i j) (h₂ i j))
  rw [(a₀).diagonal_sum hs] at h₃
  rw [(a₀).diagonal_difference hs] at h₄
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · rw [mirror_first,mirror_first]; exact h₃
  · rw [mirror_first,mirror_last]; exact h₄
  · rw [mirror_last,mirror_first]
    exact (congrArg (fun z ↦ z ∈ W) (add_comm _ _)).mpr h₄
  rw [mirror_last,mirror_last]
  exact (congrArg (fun z ↦ z ∈ W) (add_comm _ _)).mpr h₃

end UnitaryDeterminant

end ClassicalFPP
