import ClassicalFPP.SectionEightCoordinates
import ClassicalFPP.SectionFourDiagonalLie

/-! Diagonal compact subalgebra in paired matrix coordinates. -/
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

/-- Isotropic matrix coordinates of the real pair before a compact
Cartan and a choice of positive roots have been specified. -/
structure PolarizedCoordinates (P : CartanPair A g) (n : ℕ) where
  phi : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆
    skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (opposite (n := n)))
  theta (X : ℂ ⊗[ℝ] g) :
    (phi (complexificationLieEquiv P.theta X)).val = matrixTheta side (phi X).val
  imaginary (i : Fin n ⊕ Fin n) :
    complexificationConjugation g
      (phi.symm (orthogonalPairingRootVector opposite opposite_twice i i)) =
      -phi.symm (orthogonalPairingRootVector opposite opposite_twice i i)

namespace PolarizedCoordinates
variable (E : PolarizedCoordinates P n)

/-- Restriction of the defining embedding to the compact Lie algebra. -/
def compact : P.k →ₗ⁅ℂ⁆ L := E.phi.toLieHom.comp P.k.incl

theorem compact_injective : Function.Injective E.compact :=
  fun _ _ he ↦ Subtype.ext (E.phi.injective he)

theorem fixed (X : P.k) : matrixTheta (color) (E.compact X).val = (E.compact X).val := by
  have h := E.theta X.val
  rw [(cartan_compact_iff_complexTheta_fixed P _).mp X.property] at h
  exact h.symm

theorem compact_preimage (X : L) (hX : matrixTheta (color) X.val = X.val) :
    E.phi.symm X ∈ P.k := by
  rw [cartan_compact_iff_complexTheta_fixed]
  apply E.phi.injective
  apply Subtype.ext
  change (E.phi (complexificationLieEquiv P.theta (E.phi.symm X))).val =
    (E.phi (E.phi.symm X)).val
  rw [E.theta,E.phi.apply_symm_apply,hX]

/-- The inverse image of the diagonal matrices in the compact Lie algebra. -/
def torus : LieSubalgebra ℂ P.k where
  carrier := {X | (E.compact X).val.IsDiag}
  zero_mem' := by
    change (E.compact 0).val.IsDiag
    rw [map_zero]
    exact Matrix.isDiag_zero
  add_mem' {X Y} hX hY := by
    change (E.compact (X + Y)).val.IsDiag
    rw [map_add]
    exact Matrix.IsDiag.add hX hY
  smul_mem' z X hX := by
    change (E.compact (z • X)).val.IsDiag
    rw [map_smul]
    exact Matrix.IsDiag.smul z hX
  lie_mem' {X Y} hX hY := by
    change (E.compact ⁅X,Y⁆).val.IsDiag
    rw [E.compact.map_lie]
    change (⁅(E.compact X).val,(E.compact Y).val⁆).IsDiag
    rw [SectionFour.matrix_lie_eq_zero_of_isDiag hX hY]
    exact Matrix.isDiag_zero

theorem abelian : IsLieAbelian E.torus := by
  constructor
  intro X Y
  apply Subtype.ext
  apply E.compact_injective
  change E.compact ⁅X.val,Y.val⁆ = E.compact 0
  rw [E.compact.map_lie,map_zero]
  exact Subtype.ext (SectionFour.matrix_lie_eq_zero_of_isDiag X.property Y.property)

theorem diagonal_fixed (f : J → ℂ) :
    matrixTheta (color) (diagonal f) = diagonal f := by
  apply (matrixTheta_eq_self_iff _ _).mpr
  intro i j hij
  exact Matrix.isDiag_diagonal f (fun e ↦ hij (congrArg side e))

end PolarizedCoordinates

end ClassicalFPP.SectionEight
