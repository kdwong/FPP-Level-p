import AlgebraicFPP.SphericalOppositeCharacter
import AlgebraicFPP.SphericalMixedLie
import AlgebraicFPP.SphericalSimpleSubquotient
import AlgebraicFPP.SphericalMatrixSigns

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} [R : P.Presentation]

namespace SectionNine.CompactInduction
open RationalComodule SectionTen WithConv CompactMultiplicity SphericalInduction.CompactPicture
open scoped ComplexConjugate
attribute [local instance 100] LieRing.ofAssociativeRing

variable {M M' : Subgroup R.K} {X Y : GK.{0} R.pair}
  (G : CompactInduction R M' Y) (F : CompactInduction R M X)
local notation "B₀" => ℂ ⊗[ℝ] A

open SectionFour SectionFive
variable [FiniteDimensional ℂ l] {J : HC.{0} R.pair} (Γ : PairConjugation P)
  {χ ψ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ l) →ₐ[ℂ] ℂ}

/-- Let two spherical induced modules have exponents whose sum, after
conjugation of the first, is the adjoint trace on the parabolic.
If the second admits a simple Hermitian spherical constituent, the
infinitesimal character of the first is the character of that constituent. -/
theorem opposite_character
    (K : CompactRealization A) (hΓ : Γ.coordinate = CoordinateConjugation.complexification A)
    (Q : LieSubalgebra ℂ l) (t : TraceCoordinates P Q) (ζ : Q → ℂ)
    (h₁ : ∀ (U : Q) v, G.value (Y.lieAction (Γ.lie U.val) v) = conj (ζ U) * G.value v)
    (h₂ : ∀ (U : Q) w, F.value (X.lieAction U.val w) =
      (LinearMap.trace ℂ Q (LieAlgebra.ad ℂ Q U) - ζ U) * F.value w)
    (hY : HasInfinitesimalCharacter Y.lieAction χ)
    (hJ : HasInfinitesimalCharacter J.obj.lieAction ψ)
    (hsub : J.obj.IsSubquotient X)
    (hs : ∃ v : J.obj.V, v ≠ 0 ∧ ∀ k, J.obj.compactAction k v = v)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ)
    (hH : H.toForm.Nondegenerate) : χ = ψ := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  have hp : ∀ k, Γ.coordinate.point (K.complexPoints k) = K.complexPoints k := by
    intro k
    rw [hΓ]
    exact complexificationConjugation_fixed_realPoint (K.point k).ofConv
  have ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A) :=
    CompactHecke.isLinearlyReductive_of_compactPoints K.complexPoints K.regular K.separating
  obtain ⟨y,hy,hl,_,hright,_⟩ := exists_biinvariant_positive Γ.coordinate
    K.complexPoints K.regular K.separating hp
  refine spherical_paired_character R ha F hY hJ hsub hs H hH
    (G.mixedPair F Γ.coordinate y)
    (G.mixedPair_lie F Γ y K.complexPoints K.separating hp hl Q t ζ h₁ h₂)
    G.spherical ?_ ?_
  · intro k v
    rw [mixedPair_row,mixedPair_row,F.translate]
    exact hright (R.pointsEquiv k) _
  · rw [mixedPair_row,F.spherical_embed,hy]

end SectionNine.CompactInduction
end ClassicalFPP
