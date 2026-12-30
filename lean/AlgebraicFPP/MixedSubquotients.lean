import AlgebraicFPP.MixedCompactDual
import AlgebraicFPP.AdmissibleDualConstituent
import AlgebraicFPP.CartanTwistGroups

/-! The Hermitian criterion for the same constituent at opposite parameters. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.Representations ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]

open ClassicalFPP.SectionSeven

variable (X : HC.{0} R.pair)
  (hr : P.AdjointDefinedOverReal) (h : CartanEquivariant P)
  (K : CompactRealization A₀) (S U : Representations.{0} P.pairCoordinates)

local notation "V" => inCoordinates (P := P.pairCoordinates) R X
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "κ" => compactConjugation hr h
local notation "kpt" => K.complexPoints

include hr

/-- The mixed pairing embeds the twist into the dual for the compact real
form. Multiplicity one then identifies the indicated constituent with
its dual. -/
theorem compactRealFormPairing_of_mixed_subquotients (hs : Simple X)
    (hS : S.CompactAdmissible) (hx : Representations.IsSubquotient (V) S)
    (hu : Representations.IsSubquotient (V) (twisted h U))
    (δ : CompactType A₀) (ho : δ.Occurs (V).coaction)
    (hm : letI := δ.action; letI := S.coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (A) (Fin δ.dim → ℂ) S.V) = 1)
    (b : U.V →ₗ⋆[ℂ] S.V →ₗ[ℂ] ℂ) (hb : b.SeparatingLeft)
    (hk : ∀ k v w, b (atPoint ((kpt) k).ofConv U.coaction v)
      (atPoint ((kpt) k).ofConv S.coaction w) = b v w)
    (hl : ∀ (x : g₀) v w, b (U.action (1 ⊗ₜ[ℝ] x) v) w +
      b v (S.action (1 ⊗ₜ[ℝ] x) w) = 0) :
    HasCompactRealFormPairing (P := P) X := by
  obtain ⟨j, hj, _⟩ := exists_compactDual_injection_of_mixed_pairing hr h K U S b hb hk hl
  obtain ⟨N, i, q, hi, hq⟩ := hu
  have hd : Representations.IsSubquotient (V)
      (restrictedHermitianDual S (κ) R.separates P.preservesBracket) := by
    refine ⟨N, i ≫ j, q, ?_, hq⟩
    rw [linearMap_comp]
    exact hj.comp hi
  exact compactRealFormPairing_of_standard_subquotient X hr h K S hs hS hx hd δ ho hm

/-- A common constituent of the first standard module and the Cartan
twist of the opposite one is Hermitian precisely when it is fixed by
the Cartan twist. The mixed form needs only a zero left radical. -/
theorem hermitian_iff_of_mixed_subquotients (hs : Simple X)
    (hS : S.CompactAdmissible) (hx : Representations.IsSubquotient (V) S)
    (hu : Representations.IsSubquotient (V) (twisted h U))
    (δ : CompactType A₀) (ho : δ.Occurs (V).coaction)
    (hm : letI := δ.action; letI := S.coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (A) (Fin δ.dim → ℂ) S.V) = 1)
    (b : U.V →ₗ⋆[ℂ] S.V →ₗ[ℂ] ℂ) (hb : b.SeparatingLeft)
    (hk : ∀ k v w, b (atPoint ((kpt) k).ofConv U.coaction v)
      (atPoint ((kpt) k).ofConv S.coaction w) = b v w)
    (hl : ∀ (x : g₀) v w, b (U.action (1 ⊗ₜ[ℝ] x) v) w +
      b v (S.action (1 ⊗ₜ[ℝ] x) w) = 0) :
    IsIsomorphicToCartanTwist (P := P) R X ↔ IsHermitian (P := P) R X := by
  exact cartanTwist_iff_hermitian_of_pairing X hr K.real_separating hs
    (compactRealFormPairing_of_mixed_subquotients X hr h K S U hs hS hx hu δ ho hm b hb hk hl)

end ClassicalFPP.ABPTV
