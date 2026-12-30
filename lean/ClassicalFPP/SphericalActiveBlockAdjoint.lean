import ClassicalFPP.SphericalActiveSkewPart

noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.ActiveBlock

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


theorem ext_entry {X Y : Full} (h : ∀ j k, entry X j k = entry Y j k) : X = Y := by
  ext ⟨i,t⟩ ⟨j,u⟩
  exact congrArg (fun M : Small ↦ M t u) (h i j)

theorem entry_product (X Y : Full) (i j : I) :
    entry (X * Y) i j = ∑ k, entry X i k * entry Y k j := by
  ext t u
  change (X * Y) (i,t) (j,u) = _
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply]
  simp only [Matrix.mul_apply,entry,Matrix.submatrix_apply]

variable (ρ : Matrix T T ℂ →ₗ[ℂ] Matrix T T ℂ)

/-- Adjoint on a direct sum of copies of the space on which the
small matrices act. It transposes the blocks and applies the given
adjoint within each block. -/
def blockAdjoint : Full →ₗ[ℂ] Full where
  toFun X := Matrix.of fun a b ↦ ρ (entry X b.1 a.1) a.2 b.2
  map_add' X Y := by
    ext ⟨i,t⟩ ⟨j,u⟩
    change ρ (entry X j i + entry Y j i) t u = _
    rw [map_add]
    rfl
  map_smul' a X := by
    ext ⟨i,t⟩ ⟨j,u⟩
    change ρ (a • entry X j i) t u = _
    rw [map_smul]
    rfl

theorem entry_adjoint (X : Full) (i j : I) :
    entry (blockAdjoint ρ X) i j = ρ (entry X j i) := rfl

theorem adjoint_involutive (hρ : Function.Involutive ρ) :
    Function.Involutive (blockAdjoint (n := n) ρ) := by
  intro X
  apply ext_entry
  intro i j
  rw [entry_adjoint,entry_adjoint,hρ]

theorem adjoint_product (hρ : ∀ a b, ρ (a * b) = ρ b * ρ a) (X Y : Full) :
    blockAdjoint ρ (X * Y) = blockAdjoint ρ Y * blockAdjoint ρ X := by
  apply ext_entry
  intro i j
  rw [entry_adjoint,entry_product,entry_product,map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ hρ _ _

theorem adjoint_neg_iff (X : Full) :
    blockAdjoint ρ X = -X ↔ Skew ρ X := by
  constructor
  · intro h i j
    rw [← entry_adjoint,h]
    rfl
  · intro h
    exact ext_entry fun i j ↦ h j i

theorem adjoint_trace (hρ : ∀ a, Matrix.trace (ρ a) = Matrix.trace a) (X : Full) :
    Matrix.trace (blockAdjoint ρ X) = Matrix.trace X := by
  rw [Matrix.trace,Matrix.trace,Fintype.sum_prod_type,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ hρ (entry X i i)

end ClassicalFPP.SectionNine.ActiveBlock
