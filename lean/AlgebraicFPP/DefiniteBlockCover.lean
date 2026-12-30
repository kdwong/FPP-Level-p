import SharedGK.Modules.Basic
import AlgebraicFPP.MatrixCoverByBlocks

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

/-- For a real summand, the two colours of the definite compact axes
determine the covering. The tangent inclusion need only have compact
image in the ambient algebra. -/
theorem cover_of_definite_blocks (D : UnitaryMatrixCoordinates F)
    (hb : ∀ x : B, x*x = x → x = 0 ∨ x = 1) (γ : PairConjugation Q)
    (f : h ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q)
    {V : Type} (j : h → V) (r : (𝔨) → V) (K : V → Prop)
    (hr : ∀ t, K (r t)) (hi : ∀ t, j (Q.inclusion t) = r t)
    (σ : V → V) (hσ : ∀ x, j (γ.lie x) = σ (j x))
    (hc : ∀ x y, j y = σ (j x) →
      f y = -(unitarySignatureMatrix p q * (f x).conjTranspose * unitarySignatureMatrix p q))
    (hs : ∀ (X : Matrix (Fin p) (Fin p) ℂ) (Y : Matrix (Fin q) (Fin q) ℂ),
      ∃ t, f (Q.inclusion t) = unitaryBlockDiagonal X Y)
    (he : ∀ x, K (j x) → f x = unitaryBlockDiagonal
      (fun i k ↦ f x ((y₁) i) ((y₁) k)) (fun i k ↦ f x ((y₂) i) ((y₂) k)))
    (c : Fin (p+q) → Bool)
    (hx : ∀ i, i ∈ Set.range (y₁) ↔ c i = true)
    (hy : ∀ i, i ∈ Set.range (y₂) ↔ c i = false)
    (ha : ∀ {n : ℕ} (u : Fin n → Fin (p+q)), Function.Injective u → ∀ b : Bool,
      (∀ i, i ∈ Set.range u ↔ c i = b) →
        RationalMatrixDifferential (B := B) (fun t ↦ (f (Q.inclusion t)).submatrix u u)) :
    ∃ L : PairCover F.conjugation γ, ∀ z, D.lie (L.lie z) = f z := by
  have hu : Function.Injective (y₁) := fun _ _ h ↦ Sum.inl.inj (finSumFinEquiv.injective h)
  have hv : Function.Injective (y₂) := fun _ _ h ↦ Sum.inr.inj (finSumFinEquiv.injective h)
  exact unitary_cover_by_blocks (Q := Q) D hb γ f (fun x ↦ hc x _ (hσ x)) hs
    (fun t ↦ he _ ((congrArg K (hi t)).mpr (hr t)))
    (ha _ hu true hx) (ha _ hv false hy)

end ClassicalFPP.CompactFactor
