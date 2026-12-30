import SharedGK.Modules.Basic
import AlgebraicFPP.MatrixCompactCover

/-! Realization of a unitary covering by the two defining compact representations. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open TauCeti.Comodule TauCeti.GeneralLinear Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  {p q : ℕ} {g h : Type} [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]
  {F : UnitarySignatureContext P p q}
open SectionSeven
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B

local notation "y₁" => (fun i : Fin p ↦ finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin q))
local notation "y₂" => (fun j : Fin q ↦ finSumFinEquiv (Sum.inr j : Fin p ⊕ Fin q))

/-- The two diagonal blocks of the compact action determine the covering
as soon as the two differentials have rational realizations. -/
theorem unitary_cover_by_blocks (D : UnitaryMatrixCoordinates F)
    (hb : ∀ x : B, x*x = x → x = 0 ∨ x = 1) (γ : PairConjugation Q)
    (f : h ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q)
    (hc : ∀ z, f (γ.lie z) = -(unitarySignatureMatrix p q * (f z).conjTranspose *
      unitarySignatureMatrix p q))
    (hs : ∀ (X : Matrix (Fin p) (Fin p) ℂ) (Y : Matrix (Fin q) (Fin q) ℂ),
      ∃ t, f (Q.inclusion t) = unitaryBlockDiagonal X Y)
    (he : ∀ t, f (Q.inclusion t) = unitaryBlockDiagonal
      ((f (Q.inclusion t)).submatrix (y₁) (y₁)) ((f (Q.inclusion t)).submatrix (y₂) (y₂)))
    (hx : RationalMatrixDifferential (B := B) (fun t ↦ (f (Q.inclusion t)).submatrix (y₁) (y₁)))
    (hy : RationalMatrixDifferential (B := B) (fun t ↦ (f (Q.inclusion t)).submatrix (y₂) (y₂))) :
    ∃ L : PairCover F.conjugation γ, ∀ z, D.lie (L.lie z) = f z :=
  unitary_matrix_cover D hb γ f hc hs
    (fun t ↦ (f (Q.inclusion t)).submatrix (y₁) (y₁))
    (fun t ↦ (f (Q.inclusion t)).submatrix (y₂) (y₂)) he hx hy

end ClassicalFPP.CompactFactor
