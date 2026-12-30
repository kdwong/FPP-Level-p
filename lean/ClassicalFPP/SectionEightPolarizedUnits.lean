import ClassicalFPP.SectionEightPolarizedEntries

/-! Compact matrix units and their weights on the diagonal Cartan. -/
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

/-- Linear forms on the two rows of the diagonal Cartan. -/
def weight : J → Module.Dual ℂ E.torus :=
  let w := fun i : Fin n ↦ (LinearMap.proj i).comp E.coords.toLinearMap
  Sum.elim w (-w)

theorem weight_eq (i : J) (T : E.torus) :
    E.weight i T = diagonalEntries (E.coords T) i := by cases i <;> rfl

theorem weight_axis (i j : J) : E.weight i (E.axis j) =
    (if i = j then 1 else 0) - (if i = opposite j then 1 else 0) := by
  have he : E.weight i (E.axis j) = (E.compact (E.axis j).val).val i i := by
    rw [E.diagonal_entry,diagonal_apply_eq,E.weight_eq]
    rfl
  rw [he,E.axis_image,orthogonalPairingRootVector_eq_diagonal,diagonal_apply_eq]

theorem opposite_ne (i : J) : opposite i ≠ i := by cases i <;> simp [opposite]

theorem opposite_side (i : J) : side (opposite i) = !side i := by cases i <;> rfl

theorem same_side_fixed (i j : J) (h : side i = side j) :
    matrixTheta (color) (R i j).val = (R i j).val := by
  apply (matrixTheta_eq_self_iff _ _).mpr
  intro a b hab
  change (Matrix.single i j (1:ℂ) : Matrix J J ℂ) a b -
    (Matrix.single (opposite j) (opposite i) (1:ℂ) : Matrix J J ℂ) a b = 0
  have h₁ : ¬(i = a ∧ j = b) := by rintro ⟨rfl,rfl⟩; exact hab h
  have h₂ : ¬(opposite j = a ∧ opposite i = b) := by
    rintro ⟨rfl,rfl⟩
    exact hab (by rw [opposite_side,opposite_side,h])
  simp [Matrix.single_apply,h₁,h₂]

/-- A paired matrix unit in the compact algebra. -/
def unit (i j : J) (h : side i = side j) : P.k :=
  ⟨E.phi.symm (R i j),E.compact_preimage _ (same_side_fixed i j h)⟩

theorem unit_image (i j : J) (h : side i = side j) :
    E.compact (E.unit i j h) = R i j := E.phi.apply_symm_apply _

theorem unit_lie (i j : J) (h : side i = side j) (T : E.torus) :
    ⁅T.val,E.unit i j h⁆ = (E.weight i T - E.weight j T) • E.unit i j h := by
  apply E.compact_injective
  have hd : E.compact T.val =
      orthogonalPairingDiagonal (opp) opposite_twice
        (diagonalEntries (E.coords T)) (entries_opposite _) :=
    Subtype.ext (E.diag T)
  rw [E.compact.map_lie,hd,map_smul,E.unit_image,
    lie_orthogonalPairingDiagonal_rootVector,E.weight_eq,E.weight_eq]

end PolarizedCoordinates

end ClassicalFPP.SectionEight
