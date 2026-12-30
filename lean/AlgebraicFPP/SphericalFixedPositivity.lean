import SharedGK.Modules.Basic
import AlgebraicFPP.SphericalFixedSubquotient
import AlgebraicFPP.SphericalSimpleSubquotient
import AlgebraicFPP.SphericalOrderedCharacter
import AlgebraicFPP.SphericalHermitianParameter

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
local notation "Full" => Matrix (Fin (n+1) × Fin t) (Fin (n+1) × Fin t) ℂ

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
/-- A spherical constituent is positive on its trivial type as soon as
one fixed vector has positive norm. The infinitesimal character identifies
the constituent inside the ordinary principal series. -/
theorem spherical_fixed_nonneg (ν : I → ℝ) (hi : Function.Involutive ρ)
    (hinner : ∀ k : R.K, ∃ g : (Full)ˣ, ∀ Z,
      matrixAdjoint R L k Z = g.val * Z * (↑g⁻¹ : Full))
    (hc : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A) →
      CentralModuloCharacter P.inclusion (fun _ ↦ 0))
    (hJ : Simple J₀)
    (hχ : HasInfinitesimalCharacter J₀.obj.lieAction (sphericalCharacter L ν))
    (H : (inCoordinates (P := P) R J₀).InvariantHermitianForm Γ)
    (hs : ∃ v : J₀.obj.V, (∀ k, J₀.obj.compactAction k v = v) ∧ 0 < (H.toForm v v).re) :
    ∀ u ∈ (SectionFive.trivialRationalCompactType A).isotypic (inCoordinates R J₀).coaction,
      0 ≤ (H.toForm u u).re := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  have ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A) :=
    CompactHecke.isLinearlyReductive_of_compactPoints K.complexPoints K.regular K.separating
  obtain ⟨_,_,F,_⟩ := ordered_family L Γ K hΓ haxis ρ ht hK ν hi
  have hσ := orderedSeries_character L Γ K hΓ haxis ρ ht hK ν hi hinner
  have hv : ∃ v : J₀.obj.V, v ≠ 0 ∧ ∀ k, J₀.obj.compactAction k v = v := by
    obtain ⟨v,hfix,hpos⟩ := hs
    exact ⟨v,by rintro rfl; simp at hpos,hfix⟩
  have hsub := (F (Equiv.refl I)).subquotient_of_character ha (hc ha) J₀ hJ hσ hχ hv
  exact (F (Equiv.refl I)).subquotient_fixed_nonneg ha hsub H hs

end ClassicalFPP.SectionNine.CompactInduction
