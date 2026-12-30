import ClassicalFPP.SectionEightPolarizedCartan

/-! Coordinates of the real compact Cartan. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {n : ℕ}
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "σ" => complexificationConjugation g
local notation "opp" => opposite (n := n)
local notation "R" => orthogonalPairingRootVector (opp) opposite_twice
local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (opp))
local notation "color" => side (n := n)

namespace PolarizedCoordinates
variable (E : PolarizedCoordinates P n)

/-- Restriction of the diagonal entries to the first isotropic subspace. -/
def entry : E.torus →ₗ[ℂ] (Fin n → ℂ) where
  toFun X i := (E.compact X.val).val (.inl i) (.inl i)
  map_add' X Y := by
    funext i
    change (E.compact (X.val + Y.val)).val (.inl i) (.inl i) = _
    rw [map_add]
    rfl
  map_smul' z X := by
    funext i
    change (E.compact (z • X.val)).val (.inl i) (.inl i) = _
    rw [map_smul]
    rfl

theorem diagonal_entry (X : E.torus) :
    (E.compact X.val).val = diagonal (diagonalEntries (E.entry X)) := by
  have hd : (E.compact X.val).val.IsDiag := X.property
  refine (IsDiag.diagonal_diag hd).symm.trans (congrArg diagonal ?_)
  funext i
  rcases i with i|i
  · rfl
  exact (mem_orthogonalPairingLieAlgebra_iff (opp) opposite_twice _).mp
    (E.compact X.val).property (.inl i) (.inl i)

theorem entry_injective : Function.Injective E.entry := by
  intro X Y he
  apply Subtype.ext
  apply E.compact_injective
  apply Subtype.ext
  rw [E.diagonal_entry,E.diagonal_entry,he]

theorem entry_surjective : Function.Surjective E.entry := by
  intro a
  let Y := orthogonalPairingDiagonal (opp) opposite_twice (diagonalEntries a) (entries_opposite a)
  have hm := E.compact_preimage Y (diagonal_fixed (diagonalEntries a))
  have h : (⟨E.phi.symm Y,hm⟩ : P.k) ∈ E.torus := by
    change (E.phi (E.phi.symm Y)).val.IsDiag
    rw [E.phi.apply_symm_apply]
    exact isDiag_diagonal _
  refine ⟨⟨_,h⟩,?_⟩
  funext i
  change (E.phi (E.phi.symm Y)).val (Sum.inl i) (Sum.inl i) = a i
  rw [E.phi.apply_symm_apply]
  exact diagonal_apply_eq (diagonalEntries a) (.inl i)

def coords : E.torus ≃ₗ[ℂ] (Fin n → ℂ) :=
  LinearEquiv.ofBijective E.entry ⟨E.entry_injective,E.entry_surjective⟩

theorem diag (X : E.torus) :
    (E.phi X.val.val).val = diagonal (diagonalEntries (E.coords X)) := E.diagonal_entry X

theorem axis_coord (i j : Fin n) :
    E.coords (E.axis (.inl i)) j = if j = i then 1 else 0 := by
  change (E.compact (E.axis (.inl i)).val).val (.inl j) (.inl j) = _
  rw [E.axis_image,orthogonalPairingRootVector_eq_diagonal,diagonal_apply_eq]
  simp [opposite]

end PolarizedCoordinates

end ClassicalFPP.SectionEight
