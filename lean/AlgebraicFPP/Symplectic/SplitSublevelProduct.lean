import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourContentLeviProductLie

/-! Restriction to a union of signed levels, with an arbitrary
further grading on the same set of symplectic planes. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 290000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


open ClassicalFPP.SectionSix
open private joined_matrix_commute from ClassicalFPP.SectionFourContentLeviProductLie

variable {n m r : ℕ} (c d : Fin n → ℝ) (e : Fin n ≃ Fin m ⊕ Fin r)
local notation "c₁" => c ∘ e.symm ∘ Sum.inl
local notation "c₂" => c ∘ e.symm ∘ Sum.inr
local notation "d₁" => d ∘ e.symm ∘ Sum.inl
local notation "d₂" => d ∘ e.symm ∘ Sum.inr
local notation "L₁" => originalRotationLeviLie m (c₁)
local notation "L₂" => originalRotationLeviLie r (c₂)
local notation "M₁" => originalRotationLeviLie m (d₁)
local notation "M₂" => originalRotationLeviLie r (d₂)
local notation "J" => contentLeviProductLieJoin c e
local notation "T" => contentLeviProductLieJoin d e

theorem joined_in_refinement (x : L₁) (y : L₂) :
    ((J) (x,y)).val ∈ originalRotationLeviLie n d ↔ x.val ∈ (M₁) ∧ y.val ∈ (M₂) := by
  rw [mem_originalRotationLeviLie_matrix,mem_originalRotationLeviLie_matrix,
    mem_originalRotationLeviLie_matrix]
  change Commute _ (contentLeviMatrix ((J) (x,y))) ↔ _
  rw [contentLeviProductLieJoin_matrix]
  exact joined_matrix_commute d e (contentLeviMatrix x) (contentLeviMatrix y)

theorem joined_of_same_elements (x : L₁) (y : L₂) (x' : M₁) (y' : M₂)
    (hx : x.val = x'.val) (hy : y.val = y'.val) :
    ((J) (x,y)).val = ((T) (x',y')).val := by
  apply symplecticComplexification.injective
  apply Subtype.ext
  change contentLeviMatrix ((J) (x,y)) = contentLeviMatrix ((T) (x',y'))
  rw [contentLeviProductLieJoin_matrix,contentLeviProductLieJoin_matrix]
  simp only [contentLeviMatrix,hx,hy]

variable (h : originalRotationLeviLie m (d ∘ e.symm ∘ Sum.inl) ≤
    originalRotationLeviLie m (c ∘ e.symm ∘ Sum.inl))
  (K : LieSubalgebra ℂ (originalRotationLeviLie m (c ∘ e.symm ∘ Sum.inl)))
  (hk : ∀ x : originalRotationLeviLie m (c ∘ e.symm ∘ Sum.inl),
    ∀ y : originalRotationLeviLie r (c ∘ e.symm ∘ Sum.inr),
      (contentLeviProductLieJoin c e (x,y)).val ∈ originalRotationLeviLie n d ↔ x ∈ K)

include hk in
theorem joined_first_iff (x : L₁) : x ∈ K ↔ x.val ∈ (M₁) := by
  rw [← hk x 0, joined_in_refinement]
  exact and_iff_left (M₂).zero_mem

private def restrictLeviEquiv {g : Type} [LieRing g] [LieAlgebra ℂ g]
    {L M : LieSubalgebra ℂ g} (i : M ≤ L) (U : LieSubalgebra ℂ L)
    (hU : ∀ u : L, u ∈ U ↔ u.val ∈ M) : M ≃ₗ⁅ℂ⁆ U where
  toFun z := ⟨⟨z.val,i z.property⟩,(hU _).mpr z.property⟩
  invFun z := ⟨z.val.val,(hU _).mp z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := by intros; rfl

def sublevelLieEquiv : (M₁) ≃ₗ⁅ℂ⁆ K :=
  restrictLeviEquiv (L := L₁) (M := M₁) h K (joined_first_iff c d e K hk)

end ClassicalFPP.SectionFour
