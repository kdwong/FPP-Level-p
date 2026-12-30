import AlgebraicFPP.Symplectic.FibreSelection
import AlgebraicFPP.Symplectic.SymplecticAxesDiagonal

/-! The upper left matrix of the first Lie summand is extension by zero. -/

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

open PolarRestriction

theorem upper_of_blocks {X : M[I,ℂ]} {Y : M[J,ℂ]} {Z : M[L,ℂ]}
    (h : blocks s ℂ X = fromBlocks Y 0 0 Z) :
    X.toBlocks₁₁.submatrix s s = fromBlocks Y.toBlocks₁₁ 0 0 Z.toBlocks₁₁ := by
  ext (i|i) (j|j)
  · exact left_entry s h i j
  · exact congrArg (fun W : Matrix (U) (U) ℂ ↦ W (.inl (.inl i)) (.inr (.inl j))) h
  · exact congrArg (fun W : Matrix (U) (U) ℂ ↦ W (.inr (.inl i)) (.inl (.inl j))) h
  · exact congrArg (fun W : Matrix (U) (U) ℂ ↦ W (.inr (.inl i)) (.inr (.inl j))) h

theorem extend_submatrix {w : I → ℝ} {z : J → ℝ} (a : Fibre.Selection w z)
    (hs : ∀ i, s (.inl i) = a.axis i) (Y : Matrix J J ℂ) :
    (Fibre.extend a.equiv Y).submatrix s s = fromBlocks Y 0 0 (0 : Matrix L L ℂ) := by
  have hout (i : L) : a.indicator (s (.inr i)) ≠ 1 := by
    intro h
    obtain ⟨k,hk⟩ := (a.indicator_one _).mp h
    have he := s.injective ((hs k).trans hk)
    cases he
  ext (i|i) (j|j)
  · change Fibre.extend a.equiv Y (s (.inl i)) (s (.inl j)) = Y i j
    rw [hs,hs,a.extended_entry]
  · exact (Fibre.extend_inside a.equiv Y).2 _ (hout j) _
  · exact (Fibre.extend_inside a.equiv Y).1 _ (hout i) _
  · exact (Fibre.extend_inside a.equiv Y).1 _ (hout i) _

theorem extend_of_blocks {w : I → ℝ} {z : J → ℝ} (a : Fibre.Selection w z)
    (hs : ∀ i, s (.inl i) = a.axis i) {X : M[I,ℂ]} {Y : M[J,ℂ]}
    (he : blocks s ℂ X = fromBlocks Y 0 0 (0 : M[L,ℂ])) :
    Fibre.extend a.equiv Y.toBlocks₁₁ = X.toBlocks₁₁ := by
  have h := (extend_submatrix s a hs Y.toBlocks₁₁).trans (upper_of_blocks s he).symm
  ext i j
  obtain ⟨i,rfl⟩ := s.surjective i
  obtain ⟨j,rfl⟩ := s.surjective j
  exact congrArg (fun W : Matrix (J ⊕ L) (J ⊕ L) ℂ ↦ W i j) h

end ClassicalFPP.SectionFive.Axes
