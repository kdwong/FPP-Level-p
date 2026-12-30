import AlgebraicFPP.SphericalHermitianCharacter
import AlgebraicFPP.SphericalCharacterPermutation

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


open CategoryTheory SectionFour
open scoped Matrix
variable {J₀ : HC.{0} R.pair}

include K hΓ haxis ht hK in
/-- The ordered parameter of a simple spherical Hermitian module
is invariant under the product of the long Weyl element and negation. -/
theorem hermitian_parameter (ν : I → ℝ) (hi : Function.Involutive ρ)
    (hstar : ∀ X, ρ Xᴴ = (ρ X)ᴴ)
    (hinner : ∀ k : R.K, ∃ g : (Full)ˣ, ∀ Z,
      matrixAdjoint R L k Z = g.val * Z * (↑g⁻¹ : Full))
    (hc : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A) →
      CentralModuloCharacter P.inclusion (fun _ ↦ 0))
    (hJ : Simple J₀)
    (hχ : HasInfinitesimalCharacter J₀.obj.lieAction (sphericalCharacter L ν))
    (hs : ∃ v : J₀.obj.V, v ≠ 0 ∧ ∀ k, J₀.obj.compactAction k v = v)
    (H : (inCoordinates (P := P) R J₀).InvariantHermitianForm Γ)
    (hH : H.toForm.Nondegenerate) (hν : Antitone ν) :
    ∀ j, ν (Fin.rev j) = -ν j := by
  have he := hermitian_opposite L Γ K hΓ haxis ρ ht hK ν hi hstar hinner hc hJ hχ hs H hH
  obtain ⟨v,hv,_⟩ := hs
  exact parameter_opposite_of_character L J₀.obj.lieAction v hv hν hχ he

end ClassicalFPP.SectionNine.CompactInduction
