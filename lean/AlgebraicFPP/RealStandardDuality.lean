import AlgebraicFPP.CompactConjugation
import AlgebraicFPP.CompactDualType
import AlgebraicFPP.QuotientTranspose
import ClassicalFPP.CompactMultiplicityOneQuotients

/-! A simple quotient and its occurrence in the standard module of opposite sign. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.Representations ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]
  (X : HC.{0} R.pair)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "Xg" => inCoordinates (P := P.pairCoordinates) R X

variable (hr : P.AdjointDefinedOverReal)
open ClassicalFPP.SectionSeven
variable (h : CartanEquivariant P)

local notation "κ" => compactConjugation hr h
local notation "D" => fun Y ↦ restrictedHermitianDual Y (κ) R.separates P.preservesBracket

/-- The restricted Hermitian dual for the compact real form is simple
when the original Harish-Chandra module is simple. -/
theorem compactConjugation_dual_simple (hs : Simple X) : (D (Xg)).IsIrreducible := by
  obtain ⟨E⟩ := nonempty_finiteCoalgebraDecomposition R.separates R.linearReductivity
  let := E.decidable
  have hX := (inCoordinates_simple (P := P.pairCoordinates) R X).mp hs
  have hfin (U : Type) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ (A) U) : letI := c; letI := (Xg).coaction
      Module.Finite ℂ (TauCeti.Comodule.Hom ℂ (A) U (Xg).V) :=
    (Xg).finite_compactHom (inCoordinates_hc (P := P.pairCoordinates) R X) U c
  exact restrictedHermitianDual_isIrreducible_of_finiteMultiplicity (κ) R.separates P.preservesBracket
    E.summand E.internal E.finite E.trivial E.trivial_eq (Xg) hX hfin

/-- The two conjugations on the Lie algebra induce the same conjugation
on the coordinate algebra of the compact group. -/
theorem compactType_occurs_in_compactConjugationDual
    (K : CompactRealization A₀) (δ : CompactType A₀) (ho : δ.Occurs (Xg).coaction) :
    δ.Occurs (D (Xg)).coaction := by
  exact compactType_occurs_in_dual_of_fixed_points (Xg) (κ) K
    (fun k ↦ complexificationConjugation_fixed_realPoint (K.point k).ofConv) δ ho

variable (K : CompactRealization A₀) (S : Representations.{0} P.pairCoordinates)
include K in
/-- Let a simple quotient of the standard module also embed into its
dual for the compact real form. If a compact type of that quotient
occurs once in the standard module, the quotient has an invariant
pairing for the compact real form. No uniqueness of the other simple
quotients is needed. -/
theorem compactRealFormPairing_of_standard_quotient (hs : Simple X)
    (q : S ⟶ (Xg)) (hq : Function.Surjective (linearMap q))
    (i : (Xg) ⟶ D S) (hi : i ≠ 0)
    (δ : CompactType A₀) (ho : δ.Occurs (Xg).coaction) (hm : letI := δ.action; letI := S.coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (A) (Fin δ.dim → ℂ) S.V) = 1) :
    HasCompactRealFormPairing (P := P) X := by
  have hx := (inCoordinates_simple (P := P.pairCoordinates) R X).mp hs
  have hd := compactConjugation_dual_simple X hr h hs
  let p := restrictedHermitianTranspose (κ) R.separates P.preservesBracket i
  have hp : Function.Surjective (linearMap p) :=
    surjective_of_nonzero_of_irreducible p hd
      (restrictedHermitianTranspose_ne_zero (κ) R.separates P.preservesBracket i hi)
  have ho' := compactType_occurs_in_compactConjugationDual X hr h K δ ho
  obtain ⟨e⟩ := nonempty_iso_of_irreducible_quotients_of_compact_multiplicity_one
    q p hq hp hx hd R.linearReductivity δ.action ho ho' hm
  obtain ⟨H, hn⟩ :=
    exists_invariantHermitianForm_of_dualIso (Xg) (κ) R.separates P.preservesBracket hx e
  exact compactRealFormPairing_of_invariantForm hr h X hs H hn

/-- When the long intertwining operator spans its entire Hom space, the
conclusion follows by transposition without any compact multiplicity
hypothesis. -/
theorem compactRealFormPairing_of_spanning_operator (hs : Simple X)
    (q : S ⟶ (Xg)) (hq : Function.Surjective (linearMap q))
    (i : (Xg) ⟶ D S) (hi : i ≠ 0)
    (hspan : ∀ a : S ⟶ D S, ∃ c : ℂ, a = c • (q ≫ i)) :
    HasCompactRealFormPairing (P := P) X := by
  have hx := (inCoordinates_simple (P := P.pairCoordinates) R X).mp hs
  obtain ⟨H, hn⟩ := exists_invariantHermitianForm_of_spanning_intertwiner
    (κ) R.separates P.preservesBracket hx q hq i hi hspan
  exact compactRealFormPairing_of_invariantForm hr h X hs H hn

end ClassicalFPP.ABPTV
