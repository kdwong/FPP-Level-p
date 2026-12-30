import AlgebraicFPP.SphericalInfinitesimal
import AlgebraicFPP.SphericalOrderedSeries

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

variable {l : Type} [LieRing l] [LieAlgebra ℂ l]
    (L : l ≃ₗ⁅ℂ⁆ Matrix (Fin (n+1) × Fin t) (Fin (n+1) × Fin t) ℂ)

variable [NeZero t]
open scoped TensorProduct
open Langlands.HarishChandra ABPTV RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] [FiniteDimensional ℂ l]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) l} [R : P.Presentation]

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    (Γ : PairConjugation P) (K : CompactRealization A)
    (hΓ : Γ.coordinate = CoordinateConjugation.complexification A)
    (haxis : ∀ j : Fin (n+1), Γ.lie (L.symm (axis (Fin t) j)) = L.symm (axis (Fin t) j))
    (ρ : Matrix (Fin t) (Fin t) ℂ →ₗ[ℂ] Matrix (Fin t) (Fin t) ℂ)
    (ht : ∀ X, (ρ X).trace = X.trace)
    (hK : ∀ Z, Z ∈ P.inclusion.range ↔ Skew ρ (L Z))

theorem orderedSeries_character (ν : I → ℝ) (hi : Function.Involutive ρ)
    (hinner : ∀ k : R.K, ∃ g : (Full)ˣ, ∀ Z,
      matrixAdjoint R L k Z = g.val * Z * (↑g⁻¹ : Full)) :
    HasInfinitesimalCharacter
      (orderedSeries L Γ K hΓ haxis ρ ht hK ν (Equiv.refl I)).lieAction (sphericalCharacter L ν) := by
  obtain ⟨_,_,F,he⟩ := ordered_family L Γ K hΓ haxis ρ ht hK ν hi
  exact spherical_infinitesimalCharacter L ν (F _) (he (Equiv.refl I)) hinner

end ClassicalFPP.SectionNine.CompactInduction
