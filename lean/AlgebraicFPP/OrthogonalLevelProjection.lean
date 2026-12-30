import ClassicalFPP.PairedLevelEquiv

/-! Projection to the two factors of a paired level. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Classical TensorProduct
namespace ClassicalFPP.CompactFactor
set_option autoImplicit false
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 750000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {J : Type} [Fintype J] [DecidableEq J]
  {I : Type} [Fintype I] [DecidableEq I]
  {o : J → J} {s : Set J} {d : J → ℂ} {a : ℂ} {j : I → J}
local notation "L₀" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)

namespace PairedLevel
variable (E : PairedLevel o s d a j)
variable {g : Type} [LieRing g] [LieAlgebra ℂ g]
  (φ : g ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o))
  (H : g) (hd : (φ H).val = diagonal d)
variable {k : LieSubalgebra ℂ g}

theorem sum_projections
    (L : ((block φ s H) × (block φ sᶜ H)) ≃ₗ⁅ℂ⁆ k)
    (hL : ∀ (x : block φ s H) (y : block φ sᶜ H), (L (x,y)).val = x.val + y.val)
    (X : k) :
    (L.symm X).1.val + (L.symm X).2.val = X.val :=
  (hL (L.symm X).1 (L.symm X).2).symm.trans (congrArg Subtype.val (L.apply_symm_apply X))

theorem second_zero
    (L : ((block φ s H) × (block φ sᶜ H)) ≃ₗ⁅ℂ⁆ k)
    (hL : ∀ (x : block φ s H) (y : block φ sᶜ H), (L (x,y)).val = x.val + y.val)
    (X : k) (hX : Supported s (φ X.val).val) :
    (L.symm X).2 = 0 := by
  have he := sum_projections φ H L hL X
  have hy : (L.symm X).2.val = X.val - (L.symm X).1.val :=
    (sub_eq_iff_eq_add.mpr (he.symm.trans (add_comm _ _))).symm
  apply Subtype.ext
  refine block_disjoint φ s H ⟨?_,(L.symm X).2.property.2⟩ (L.symm X).2.property
  rw [hy,map_sub]
  exact hX.sub (L.symm X).1.property.1

include E hd in
theorem first_entry
    (L : ((block φ s H) × (block φ sᶜ H)) ≃ₗ⁅ℂ⁆ k)
    (hL : ∀ (x : block φ s H) (y : block φ sᶜ H), (L (x,y)).val = x.val + y.val)
    (X : k) (i k' : I) :
    E.equiv φ H hd (L.symm X).1 i k' = (φ X.val).val (j i) (j k') := by
  have h0 : (φ (L.symm X).2.val).val (j i) (j k') = 0 := by
    by_contra h
    exact ((L.symm X).2.property.1 _ _ h).1 ((E.support _).mpr (Or.inl (E.eigen i)))
  rw [E.equiv_apply,← sum_projections φ H L hL X,map_add]
  change _ = (φ (L.symm X).1.val).val (j i) (j k') + (φ (L.symm X).2.val).val (j i) (j k')
  rw [h0,add_zero]

include E hd in
theorem first_diagonal
    (L : ((block φ s H) × (block φ sᶜ H)) ≃ₗ⁅ℂ⁆ k)
    (hL : ∀ (x : block φ s H) (y : block φ sᶜ H), (L (x,y)).val = x.val + y.val)
    (X : k) (u : J → ℂ) (hu : (φ X.val).val = diagonal u) :
    E.equiv φ H hd (L.symm X).1 = diagonal (u ∘ j) := by
  ext i k'
  rw [E.first_entry φ H hd L hL,hu]
  simp [Matrix.diagonal_apply,E.injective.eq_iff]

end PairedLevel
end ClassicalFPP.CompactFactor
