import AlgebraicFPP.Symplectic.SymplecticAxesDiagonal

/-! Matrix centralizers of a diagonal element on orthogonal summands. -/

noncomputable section
open Matrix LieAlgebra
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] (s : J ⊕ L ≃ I)
local notation "D[" X "]" => (X ⊕ X)
local notation "M[" X "," R "]" => Matrix (D[X]) (D[X]) R
local notation "U" => D[J] ⊕ D[L]
local notation "sp[" X "]" => LieAlgebra.Symplectic.sp X ℂ

theorem central_diagonal (u : I → ℂ) (X : Matrix I I ℂ) :
    diagonal u * X = X * diagonal u ↔ ∀ i j, u i ≠ u j → X i j = 0 := by
  constructor
  · intro h i j hij
    have he := congrArg (fun W : Matrix I I ℂ ↦ W i j) h
    change (diagonal u * X) i j = (X * diagonal u) i j at he
    rw [diagonal_mul,mul_diagonal,mul_comm (X i j)] at he
    exact Classical.byContradiction fun hn ↦ hij (mul_right_cancel₀ hn he)
  · intro h
    ext i j
    rw [diagonal_mul,mul_diagonal]
    by_cases hij : u i = u j
    · rw [hij,mul_comm]
    · rw [h i j hij,mul_zero,zero_mul]

theorem central_blocks (Y A : Matrix J J ℂ) (Z B : Matrix L L ℂ) :
    fromBlocks A 0 0 B * fromBlocks Y 0 0 Z =
        fromBlocks Y 0 0 Z * fromBlocks A 0 0 B ↔
      A * Y = Y * A ∧ B * Z = Z * B := by
  simp only [fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,
    fromBlocks_inj,true_and]

/-- If the second diagonal has no zero entries, a commuting
matrix preserves each of the two summands. -/
theorem central_zero (u : L → ℂ) (hu : ∀ i, u i ≠ 0)
    (X : Matrix (J ⊕ L) (J ⊕ L) ℂ) :
    fromBlocks (0 : Matrix J J ℂ) 0 0 (diagonal u) * X =
        X * fromBlocks (0 : Matrix J J ℂ) 0 0 (diagonal u) ↔
      ∃ Y Z, X = fromBlocks Y 0 0 Z ∧ diagonal u * Z = Z * diagonal u := by
  constructor
  · intro h
    have hs := h
    have hd : fromBlocks (0 : Matrix J J ℂ) 0 0 (diagonal u) =
        diagonal (Sum.elim (0 : J → ℂ) u) := by
      rw [← fromBlocks_diagonal,show diagonal (0 : J → ℂ) = 0 from diagonal_zero]
    rw [hd,central_diagonal] at hs
    have h₁ : X.toBlocks₁₂ = 0 := by
      ext i j
      exact hs (.inl i) (.inr j) (Ne.symm (hu j))
    have h₂ : X.toBlocks₂₁ = 0 := by
      ext i j
      exact hs (.inr i) (.inl j) (hu i)
    have he : X = fromBlocks X.toBlocks₁₁ 0 0 X.toBlocks₂₂ := by
      simpa only [h₁,h₂] using (Matrix.fromBlocks_toBlocks X).symm
    refine ⟨_,_,he,?_⟩
    have hh := (central_blocks X.toBlocks₁₁ 0 X.toBlocks₂₂ (diagonal u)).mp
    exact (hh (by rw [← he]; exact h)).2
  · rintro ⟨Y,Z,rfl,h⟩
    exact (central_blocks Y 0 Z _).mpr ⟨by rw [Matrix.zero_mul,Matrix.mul_zero],h⟩

theorem central_congr (u v : I → ℂ) (h : ∀ i j, u i = u j ↔ v i = v j) (X : Matrix I I ℂ) :
    diagonal u * X = X * diagonal u ↔ diagonal v * X = X * diagonal v := by
  rw [central_diagonal,central_diagonal]
  simp only [Ne,h]

end ClassicalFPP.SectionFive.Axes
