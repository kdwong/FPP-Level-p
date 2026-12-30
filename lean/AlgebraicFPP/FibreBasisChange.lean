import AlgebraicFPP.Symplectic.FibreMatrices

/-! Restriction of products of matrices between two decompositions into eigenspaces. -/
noncomputable section
open Matrix LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace PolarRestriction.Fibre
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {w t z : I → ℝ} {x : ℝ}
  (e : J ≃ {i // w i = x}) (f : J ≃ {i // t i = x}) (g : J ≃ {i // z i = x})

local notation "M" => Matrix I I ℂ
local notation "N" => Matrix J J ℂ

/-- An operator sends every eigenspace for t to the eigenspace
of the same eigenvalue for w. -/
def Respects (w t : I → ℝ) (A : M) : Prop := ∀ i j, w i ≠ t j → A i j = 0

theorem Respects.mul {A B : M} (ha : Respects w t A) (hb : Respects t z B) :
    Respects w z (A * B) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases he : w i = t k
  · rw [hb k j (fun h' ↦ h (he.trans h')),mul_zero]
  rw [ha i k he,zero_mul]

theorem Inside.left {A B : M} (ha : Respects w t A) (hb : Inside t x B) :
    (∀ i, w i ≠ x → ∀ j, (A * B) i j = 0) ∧
      ∀ j, t j ≠ x → ∀ i, (A * B) i j = 0 := by
  constructor
  · intro i h j
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : t k = x
    · rw [ha i k (fun he ↦ h (he.trans hk)),zero_mul]
    rw [hb.1 k hk,mul_zero]
  intro j h i
  simp [Matrix.mul_apply,hb.2 j h]

theorem Inside.sandwich {A B C : M} (ha : Respects w t A) (hb : Inside t x B)
    (hc : Respects t w C) : Inside w x (A * B * C) := by
  obtain ⟨hl,hr⟩ := Inside.left ha hb
  constructor
  · intro i hi j
    simp [Matrix.mul_apply,hl i hi]
  intro j hj i
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : t k = x
  · rw [hc k j (fun he ↦ hj (he.symm.trans hk)),mul_zero]
  rw [hr k hk,zero_mul]

def between (A : M) : N :=
  A.submatrix (fun i ↦ (e i).val) (fun j ↦ (f j).val)

theorem between_mul (A B : M) (ha : Respects w t A) :
    between e g (A * B) = between e f A * between f g B := by
  ext i j
  change ∑ k, A (e i).val k * B k (g j).val =
    ∑ k, A (e i).val (f k).val * B (f k).val (g j).val
  symm
  refine Fintype.sum_of_injective (fun u ↦ (f u).val)
    (fun _ _ h ↦ f.injective (Subtype.ext h)) _ _ ?_ (fun _ ↦ rfl)
  intro l hl
  have ht : t l ≠ x := by
    intro h
    exact hl ⟨f.symm ⟨l,h⟩,congrArg Subtype.val (f.apply_symm_apply ⟨l,h⟩)⟩
  rw [ha _ _ (fun h ↦ ht (h.symm.trans (e i).property)),zero_mul]

theorem between_one : between e e (1 : M) = 1 := by
  ext i j
  have he : (e i).val = (e j).val ↔ i = j :=
    ⟨fun h ↦ e.injective (Subtype.ext h),by rintro rfl; rfl⟩
  simp only [between,Matrix.submatrix_apply,Matrix.one_apply,he]

end PolarRestriction.Fibre

end ClassicalFPP
