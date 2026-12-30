import AlgebraicFPP.SphericalMatrixAdjoint
import ClassicalFPP.SectionFourMatrixBorel

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionNine.CompactInduction
open ActiveBlock SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n t : ℕ}
local notation "I" => Fin (n+1)
local notation "T" => Fin t
local notation "J" => Fin (n+1) × Fin t
local notation "N" => (n+1)*t
local notation "Full" => Matrix (Fin (n+1) × Fin t) (Fin (n+1) × Fin t) ℂ
local notation "Flat" => Matrix (Fin ((n+1)*t)) (Fin ((n+1)*t)) ℂ

/-- Reverse the order of whole blocks. In these coordinates the chosen
parabolic contains the standard lower triangular Borel. -/
def lowerOrder (n t : ℕ) : Fin (n+1) × Fin t ≃ Fin ((n+1)*t) :=
  (Equiv.prodCongr Fin.revPerm (Equiv.refl _)).trans finProdFinEquiv

theorem lowerOrder_val (i : I) (a : T) :
    (lowerOrder n t (i,a)).val = a.val + t * (n - i.val) := by
  change a.val + t * i.rev.val = _
  rw [Fin.val_rev]
  congr 2
  omega

theorem lowerOrder_lt {i j : I} (h : j < i) (a b : T) :
    lowerOrder n t (i,a) < lowerOrder n t (j,b) := by
  rw [Fin.lt_def,lowerOrder_val,lowerOrder_val]
  have hk : (n - i.val) + 1 ≤ n - j.val := by omega
  have ht := Nat.mul_le_mul_left t hk
  rw [Nat.mul_add,mul_one] at ht
  omega

def orderedMatrices (n t : ℕ) :
    Matrix (Fin (n+1) × Fin t) (Fin (n+1) × Fin t) ℂ ≃ₐ[ℂ]
      Matrix (Fin ((n+1)*t)) (Fin ((n+1)*t)) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (lowerOrder n t)

theorem orderedMatrices_symm (X : Flat) (u v : J) :
    (orderedMatrices n t).symm X u v = X (lowerOrder n t u) (lowerOrder n t v) := rfl

theorem lowerStrict_upperBlocks (X : matrixLowerStrictLie (N)) :
    (orderedMatrices n t).symm X.val ∈ triangular n T := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  exact X.property _ _ (lowerOrder_lt (lt_of_not_ge h) a b).le

theorem diagonal_upperBlocks (X : matrixDiagonalLie (N)) :
    (orderedMatrices n t).symm X.val ∈ triangular n T := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  exact X.property (lowerOrder_lt (lt_of_not_ge h) a b).ne

end ClassicalFPP.SectionNine.CompactInduction
