import ClassicalFPP.SymplecticProductEmbedding
import ClassicalFPP.SymplecticReindex

/-! Simultaneous reindexing of symplectic pairs of axes. -/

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

variable (R : Type) [CommRing R]

/-- First label the original axes by the two families, then group
each family with its symplectic partners. -/
def blocks : M[I,R] ≃ₐ[R] Matrix (U) (U) R :=
  (symplecticCoordinateReindex (S := R) s.symm).trans
    (quaternionicCompactBlockCoordinatesRing J L R)

variable {R} {S : Type} [CommRing S]

theorem blocks_map (X : M[I,R]) (f : R → S) :
    blocks s S (X.map f) = (blocks s R X).map f := rfl

theorem blocks_transpose (X : M[I,R]) :
    blocks s R X.transpose = (blocks s R X).transpose := rfl

theorem blocks_J :
    blocks s R (Matrix.J I R) = fromBlocks (Matrix.J J R) 0 0 (Matrix.J L R) := by
  unfold blocks
  rw [AlgEquiv.trans_apply,symplecticCoordinateReindex_J,
    quaternionicCompactBlockCoordinatesRing_J]

theorem blocks_symplectic {X : M[I,R]} {Y : M[J,R]} {Z : M[L,R]}
    (h : blocks s R X = fromBlocks Y 0 0 Z) :
    X ∈ Matrix.symplecticGroup I R ↔
      Y ∈ Matrix.symplecticGroup J R ∧ Z ∈ Matrix.symplecticGroup L R := by
  have he : symplecticCoordinateReindex s.symm X =
      (quaternionicCompactBlockCoordinatesRing J L R).symm (fromBlocks Y 0 0 Z) :=
    (quaternionicCompactBlockCoordinatesRing J L R).eq_symm_apply.mpr h
  rw [← symplecticCoordinateReindex_mem_iff s.symm X,he,symplectic_directSum_mem_iff]

theorem blocks_lie {X : M[I,ℂ]} {Y : M[J,ℂ]} {Z : M[L,ℂ]}
    (h : blocks s ℂ X = fromBlocks Y 0 0 Z) :
    X ∈ sp[I] ↔ Y ∈ sp[J] ∧ Z ∈ sp[L] := by
  simp only [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule]
  change X.transpose * Matrix.J I ℂ = Matrix.J I ℂ * (-X) ↔
    Y.transpose * Matrix.J J ℂ = Matrix.J J ℂ * (-Y) ∧
    Z.transpose * Matrix.J L ℂ = Matrix.J L ℂ * (-Z)
  rw [← (blocks s ℂ).injective.eq_iff]
  simp only [map_mul,map_neg,blocks_transpose,blocks_J,h,Matrix.fromBlocks_transpose,
    Matrix.transpose_zero,Matrix.fromBlocks_neg,Matrix.fromBlocks_multiply,Matrix.mul_zero,
    Matrix.zero_mul,neg_zero,zero_add,add_zero,Matrix.fromBlocks_inj,true_and]

theorem left_entry {X : M[I,R]} {Y : M[J,R]} {Z : M[L,R]}
    (h : blocks s R X = fromBlocks Y 0 0 Z) (i j : J) :
    X (.inl (s (.inl i))) (.inl (s (.inl j))) = Y (.inl i) (.inl j) :=
  congrArg (fun W : Matrix (U) (U) R ↦ W (.inl (.inl i)) (.inl (.inl j))) h

end ClassicalFPP.SectionFive.Axes
