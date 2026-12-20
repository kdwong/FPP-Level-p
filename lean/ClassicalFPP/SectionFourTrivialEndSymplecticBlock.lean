import ClassicalFPP.SectionFourTrivialExchangeLieBlock
import ClassicalFPP.SymplecticReindex

/-! The symplectic block on the active end coordinates. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Matrix TensorProduct
set_option autoImplicit false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  (e : I ⊕ L ≃ Fin n)

local notation "Idx" => Fin n ⊕ Fin n
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "sp" i:arg => LieAlgebra.Symplectic.sp i ℂ
local notation "M" i:arg => Matrix (i ⊕ i) (i ⊕ i) ℂ

/-- Rearrange the two active symplectic halves and the two complementary halves. -/
def endBlockAxes : (I ⊕ I) ⊕ (L ⊕ L) ≃ Idx :=
  (Equiv.sumSumSumComm I I L L).trans (Equiv.sumCongr e e)

local notation "F" => Matrix.reindexAlgEquiv ℂ ℂ (endBlockAxes e)
local notation "inA" => (fun i : I ⊕ I ↦ endBlockAxes e (Sum.inl i))

private theorem endBlockReindex_transpose (Z : Matrix ((I ⊕ I) ⊕ (L ⊕ L)) ((I ⊕ I) ⊕ (L ⊕ L)) ℂ) :
    (F Z).transpose = F Z.transpose := by
  ext i j
  rfl

theorem endBlockAxes_form :
    F (Matrix.fromBlocks (Matrix.J I ℂ) 0 0 (Matrix.J L ℂ)) = Matrix.J (Fin n) ℂ := by
  have h (i : (I ⊕ I) ⊕ (L ⊕ L)) (j : (I ⊕ I) ⊕ (L ⊕ L)) :
      (Matrix.fromBlocks (Matrix.J I ℂ) 0 0 (Matrix.J L ℂ)) i j =
        (Matrix.J (Fin n) ℂ) (endBlockAxes e i) (endBlockAxes e j) := by
    rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
      simp [endBlockAxes, Equiv.sumSumSumComm, Matrix.J, Matrix.one_apply, e.injective.eq_iff]
  ext i j
  obtain ⟨i,rfl⟩ := (endBlockAxes e).surjective i
  obtain ⟨j,rfl⟩ := (endBlockAxes e).surjective j
  change (Matrix.fromBlocks (Matrix.J I ℂ) 0 0 (Matrix.J L ℂ))
    ((endBlockAxes e).symm (endBlockAxes e i)) ((endBlockAxes e).symm (endBlockAxes e j)) = _
  simpa only [Equiv.symm_apply_apply] using h i j

/-- Embed a symplectic Lie algebra by zero extension on the complement. -/
def endSymplecticBlock : sp I →ₗ⁅ℂ⁆ sp (Fin n) where
  toFun X := ⟨F (Matrix.fromBlocks X.val 0 0 0), by
    change F (Matrix.fromBlocks X.val 0 0 0) ∈ skewAdjointMatricesLieSubalgebra (Matrix.J (Fin n) ℂ)
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
    change (F (Matrix.fromBlocks X.val 0 0 0)).transpose * Matrix.J (Fin n) ℂ =
      Matrix.J (Fin n) ℂ * -(F (Matrix.fromBlocks X.val 0 0 0))
    have hX := X.property
    change X.val ∈ skewAdjointMatricesLieSubalgebra (Matrix.J I ℂ) at hX
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at hX
    change X.val.transpose * Matrix.J I ℂ = Matrix.J I ℂ * -X.val at hX
    rw [← endBlockAxes_form e, endBlockReindex_transpose e, ← map_neg, ← map_mul, ← map_mul]
    congr 1
    simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, hX]⟩
  map_add' X Y := by
    apply Subtype.ext
    change F (Matrix.fromBlocks (X.val + Y.val) 0 0 0) =
      F (Matrix.fromBlocks X.val 0 0 0) + F (Matrix.fromBlocks Y.val 0 0 0)
    rw [← map_add]
    simp [Matrix.fromBlocks_add]
  map_smul' c X := by
    apply Subtype.ext
    change F (Matrix.fromBlocks (c • X.val) 0 0 0) =
      c • F (Matrix.fromBlocks X.val 0 0 0)
    rw [← map_smul]
    simp [Matrix.fromBlocks_smul]
  map_lie' {X Y} := by
    apply Subtype.ext
    change F (Matrix.fromBlocks (X.val * Y.val - Y.val * X.val) 0 0 0) =
      F (Matrix.fromBlocks X.val 0 0 0) * F (Matrix.fromBlocks Y.val 0 0 0) -
        F (Matrix.fromBlocks Y.val 0 0 0) * F (Matrix.fromBlocks X.val 0 0 0)
    rw [← map_mul, ← map_mul, ← map_sub]
    congr 1
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.sub_apply]

/-- The only nonzero entries of the zero extension are those on the
active symplectic coordinates. -/
theorem endSymplecticBlock_entry (X : sp I)
    (i j : (I ⊕ I) ⊕ (L ⊕ L)) :
    (endSymplecticBlock e X).val (endBlockAxes e i) (endBlockAxes e j) =
      Matrix.fromBlocks X.val 0 0 0 i j := by
  change Matrix.fromBlocks X.val 0 0 0 ((endBlockAxes e).symm (endBlockAxes e i))
    ((endBlockAxes e).symm (endBlockAxes e j)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem endSymplecticBlock_injective : Function.Injective (endSymplecticBlock e) := by
  intro X Y h
  apply Subtype.ext
  ext i j
  have he := congrArg (fun Z : sp (Fin n) ↦ Z.val (inA i) (inA j)) h
  simpa only [endSymplecticBlock_entry, Matrix.fromBlocks_apply₁₁] using he

/-- A symplectic matrix supported on the active coordinates is the zero
extension of its restriction to those coordinates. -/
theorem exists_endSymplecticBlock_of_support (Y : sp (Fin n))
    (hs : ∀ i j, Y.val i j ≠ 0 → i ∈ Set.range inA ∧ j ∈ Set.range inA) :
    ∃ X : sp I, endSymplecticBlock e X = Y := by
  let Z := (F).symm Y.val
  let X := Z.toBlocks₁₁
  have hz (i j : (I ⊕ I) ⊕ (L ⊕ L)) : Z i j = Y.val (endBlockAxes e i) (endBlockAxes e j) := rfl
  have he : Z = Matrix.fromBlocks X 0 0 0 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · rw [hz]
      change Y.val (inA i) (endBlockAxes e (.inr j)) = 0
      by_contra h
      obtain ⟨k,hk⟩ := (hs _ _ h).2
      exact Sum.inl_ne_inr ((endBlockAxes e).injective hk)
    · rw [hz]
      change Y.val (endBlockAxes e (.inr i)) (inA j) = 0
      by_contra h
      obtain ⟨k,hk⟩ := (hs _ _ h).1
      exact Sum.inl_ne_inr ((endBlockAxes e).injective hk)
    · rw [hz]
      change Y.val (endBlockAxes e (.inr i)) (endBlockAxes e (.inr j)) = 0
      by_contra h
      obtain ⟨k,hk⟩ := (hs _ _ h).1
      exact Sum.inl_ne_inr ((endBlockAxes e).injective hk)
  have hX : X ∈ sp I := by
    have hY := Y.property
    change Y.val ∈ skewAdjointMatricesLieSubalgebra (Matrix.J (Fin n) ℂ) at hY
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at hY
    change Y.val.transpose * Matrix.J (Fin n) ℂ = Matrix.J (Fin n) ℂ * -Y.val at hY
    have hZY : F Z = Y.val := (F).apply_symm_apply _
    rw [← hZY, ← endBlockAxes_form e, endBlockReindex_transpose e, ← map_neg, ← map_mul,
      ← map_mul, (F).injective.eq_iff, he] at hY
    have h := congrArg (fun W ↦ Matrix.toBlocks₁₁ W) hY
    change X ∈ skewAdjointMatricesLieSubalgebra (Matrix.J I ℂ)
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
    change X.transpose * Matrix.J I ℂ = Matrix.J I ℂ * -X
    simpa [Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg] using h
  refine ⟨⟨X,hX⟩, Subtype.ext ?_⟩
  change F (Matrix.fromBlocks X 0 0 0) = Y.val
  rw [← he, (F).apply_symm_apply]

end ClassicalFPP.SectionFour
