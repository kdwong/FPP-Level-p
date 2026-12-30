import AlgebraicFPP.CartanTwistForms
import AlgebraicFPP.CartanTwistComparison
import ClassicalFPP.CompactCoalgebraDecomposition
import ClassicalFPP.RestrictedHermitianDualIrreducibility
import ClassicalFPP.PairInvariantHermitianDual
import SharedGK.RationalRepresentations.Reductivity

/-! The algebraic implication in the real infinitesimal character criterion. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.Representations ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

universe u

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]
  (X : HC.{u} R.pair)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "V" => inCoordinates (P := P.pairCoordinates) R X

variable (hr : P.AdjointDefinedOverReal)
  (hd : SeparatingPointFamily (fun k : A₀ →ₐ[ℝ] ℝ ↦ complexPoint A₀ k))

local notation "γ" => P.pairCoordinatesConjugation hr
local notation "D" => restrictedHermitianDual (V) (γ) R.separates P.preservesBracket
local notation "ev" => restrictedHermitianEvaluation (V) (γ) R.separates P.preservesBracket

/-- The restricted Hermitian dual of a simple Harish-Chandra module is simple.
The finite multiplicities and the compact coalgebra decomposition come
from the given algebraic Harish-Chandra pair. -/
theorem cartan_dual_irreducible (hs : Simple X) : (D).IsIrreducible := by
  obtain ⟨E⟩ := nonempty_finiteCoalgebraDecomposition R.separates R.linearReductivity
  letI := E.decidable
  have hX := (inCoordinates_simple (P := P.pairCoordinates) R X).mp hs
  have hfin (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ (A) U) : letI := c; letI := (V).coaction
      Module.Finite ℂ (TauCeti.Comodule.Hom ℂ (A) U (V).V) :=
    (V).finite_compactHom (inCoordinates_hc (P := P.pairCoordinates) R X) U c
  exact restrictedHermitianDual_isIrreducible_of_finiteMultiplicity (γ) R.separates P.preservesBracket
    E.summand E.internal E.finite E.trivial E.trivial_eq (V) hX hfin

include hd in
/-- Hermiticity is equivalent to an isomorphism with the restricted
Hermitian dual. Only density of the real compact points is needed to
extend invariance to the complex compact group. -/
theorem hermitian_iff_cartan_dual (hs : Simple X) :
    IsHermitian (P := P) R X ↔ Nonempty ((V) ≅ (D)) := by
  have hX := (inCoordinates_simple (P := P.pairCoordinates) R X).mp hs
  constructor
  · rintro ⟨H, hH⟩
    let b := H.toPairForm X hr hd
    let f := formToRestrictedHermitianDual (V) (γ) R.separates P.preservesBracket
      b.toForm b.lieInvariant b.compactInvariant
    have hi : Function.Injective (linearMap f) :=
      formToRestrictedHermitianDual_injective (V) (γ) R.separates P.preservesBracket
        b.toForm b.lieInvariant b.compactInvariant hH
    have hn : linearMap f ≠ 0 := by
      letI : Nontrivial X.obj.V := hX.1
      obtain ⟨v, hv⟩ := exists_ne (0 : X.obj.V)
      intro h
      exact hv (hi (by rw [h]; rfl))
    have hD := cartan_dual_irreducible X hr hs
    exact ⟨isoOfBijective f (bijective_of_twisted_intertwiner (V) (D) hX hD id
      Function.surjective_id (linearMap f) hn (morphism_intertwines f).2 (morphism_intertwines f).1)⟩
  · rintro ⟨e⟩
    obtain ⟨H, hn⟩ := exists_invariantHermitianForm_of_dualIso (V) (γ)
      R.separates P.preservesBracket hX e
    exact ⟨InvariantHermitianForm.ofPairForm X hr H, hn⟩

include hr hd in
/-- Theorem 2.4 for any simple module admitting an invariant pairing
for the compact real form. No positivity assumption is required. -/
theorem cartanTwist_iff_hermitian_of_pairing (hs : Simple X)
    (hc : HasCompactRealFormPairing (P := P) X) :
    IsIsomorphicToCartanTwist (P := P) R X ↔ IsHermitian (P := P) R X := by
  obtain ⟨f, hf, hk, hl⟩ := exists_cartan_twisted_dual_map X hr hd hc
  have he := cartanTwist_iff_iso_of_twisted_map X (D) hs (cartan_dual_irreducible X hr hs)
    f hf hk hl
  exact he.trans (hermitian_iff_cartan_dual X hr hd hs).symm

/-- The remaining existence assertion for a real infinitesimal character.
The form is invariant for the compact real form and can be indefinite. -/
def CompactRealFormPairingStatement (P : CartanPair A₀ g₀)
    [R : P.pairCoordinates.Presentation] : Prop :=
  ∀ (Z : HC.{u} R.pair) (C : PositiveCartan (ℂ ⊗[ℝ] g₀)), Simple Z →
    C.HasRealInfinitesimalCharacter Z.obj.lieAction → HasCompactRealFormPairing (P := P) Z

include hr hd in
/-- The compact real form existence theorem implies the Hermitian
criterion used in the paper. -/
theorem hermitianCriterion_of_compactRealForm
    (h : CompactRealFormPairingStatement P) : HermitianCriterionStatement.{u,u,u} P := by
  intro Z C hs hχ
  exact cartanTwist_iff_hermitian_of_pairing Z hr hd hs (h Z C hs hχ)

end ClassicalFPP.ABPTV
