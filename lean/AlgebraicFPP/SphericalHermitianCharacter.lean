import AlgebraicFPP.SphericalBlockCharacters
import AlgebraicFPP.SphericalOrderedCharacter
import AlgebraicFPP.SphericalMatrixTrace
import AlgebraicFPP.SphericalRealStructure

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
/-- A spherical Hermitian Harish-Chandra module has the same
infinitesimal character at the two opposite split parameters. -/
theorem hermitian_opposite (ν : I → ℝ) (hi : Function.Involutive ρ)
    (hstar : ∀ X, ρ Xᴴ = (ρ X)ᴴ)
    (hinner : ∀ k : R.K, ∃ g : (Full)ˣ, ∀ Z,
      matrixAdjoint R L k Z = g.val * Z * (↑g⁻¹ : Full))
    (hc : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A) →
      CentralModuloCharacter P.inclusion (fun _ ↦ 0))
    (hJ : Simple J₀)
    (hχ : HasInfinitesimalCharacter J₀.obj.lieAction (sphericalCharacter L ν))
    (hs : ∃ v : J₀.obj.V, v ≠ 0 ∧ ∀ k, J₀.obj.compactAction k v = v)
    (H : (inCoordinates (P := P) R J₀).InvariantHermitianForm Γ)
    (hH : H.toForm.Nondegenerate) :
    sphericalCharacter L (-ν) = sphericalCharacter L ν := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  have ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A) :=
    CompactHecke.isLinearlyReductive_of_compactPoints K.complexPoints K.regular K.separating
  obtain ⟨_,_,G,hg⟩ := ordered_family L Γ K hΓ haxis ρ ht hK (-ν) hi
  obtain ⟨_,_,F,hf⟩ := ordered_family L Γ K hΓ haxis ρ ht hK ν hi
  obtain ⟨t₀⟩ := matrix_trace_coordinates L ρ (map_zero ρ) (map_neg ρ) hi hK hstar
  have hX := orderedSeries_character L Γ K hΓ haxis ρ ht hK ν hi hinner
  have hY := orderedSeries_character L Γ K hΓ haxis ρ ht hK (-ν) hi hinner
  have hsub := (F (Equiv.refl I)).subquotient_of_character ha (hc ha) J₀ hJ hX hχ hs
  exact block_opposite_character L Γ K hΓ t₀ (upperBlocks_real L Γ haxis) ν
    (G (Equiv.refl I)) (F (Equiv.refl I)) (hg _) (hf _) hY hχ hsub hs H hH

end ClassicalFPP.SectionNine.CompactInduction
