import AlgebraicFPP.RealStandardDuality
import ClassicalFPP.CompactMultiplicityOneSubquotients
import ClassicalFPP.UnitaryPairDecomposition
import ClassicalFPP.PairHermitianMultiplicity
import ClassicalFPP.CompactHeckeIntegral
import ClassicalFPP.RightCohomologicalVanishing

/-! Common simple constituents of an admissible module and its Hermitian dual. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.Representations ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.Representations

universe u
variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation]
  (γ : PairConjugation P) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "D" => fun Y ↦ restrictedHermitianDual Y γ R.separates hP

/-- If an admissible module has a given constituent in its Hermitian
dual, it contains the Hermitian dual of that constituent as a subquotient. -/
theorem dual_subquotient_of_dual {X S : Representations.{u} P}
    (hS : S.CompactAdmissible) (hx : Representations.IsSubquotient X (D S)) :
    Representations.IsSubquotient (D X) S := by
  obtain ⟨E⟩ := nonempty_finiteCoalgebraDecomposition R.separates R.linearReductivity
  let := E.decidable
  let l := CompactHecke.localUnit E.summand E.internal (Singleton.singleton E.trivial)
  have hl := CompactHecke.integralAtTrivial_left E.summand E.internal E.trivial E.trivial_eq
  have h₁ := CompactHecke.integralAtTrivial_one E.summand E.internal E.trivial E.trivial_eq
  let e := restrictedHermitianBidualIso_of_finiteMultiplicity γ R.separates hP
    E.summand E.internal E.finite E.trivial E.trivial_eq S hS
  obtain ⟨N, i, q, hi, hq⟩ :=
    restrictedHermitianDual_isPairSubquotient γ R.separates hP l hl h₁ hx
  refine ⟨N, i ≫ e.inv, q, ?_, hq⟩
  rw [linearMap_comp]
  exact (injective_of_mono e.inv).comp hi

end ClassicalFPP.Representations

namespace ClassicalFPP.ABPTV

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]
  (X : HC.{0} R.pair)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "V" => inCoordinates (P := P.pairCoordinates) R X

variable (hr : P.AdjointDefinedOverReal)
open ClassicalFPP.SectionSeven
variable (h : CartanEquivariant P)

local notation "κ" => compactConjugation hr h
local notation "D" => fun Y ↦ restrictedHermitianDual Y (κ) R.separates P.preservesBracket

variable (K : CompactRealization A₀) (S : Representations.{0} P.pairCoordinates)

include K in
/-- A common constituent of an admissible standard module and its dual
for the compact real form is self-dual if it contains a compact type of
multiplicity one in the standard module. It may occur in an intermediate
layer of either module. -/
theorem compactRealFormPairing_of_standard_subquotient (hs : Simple X)
    (hS : S.CompactAdmissible) (hx : Representations.IsSubquotient (V) S)
    (hd : Representations.IsSubquotient (V) (D S))
    (δ : CompactType A₀) (ho : δ.Occurs (V).coaction)
    (hm : letI := δ.action; letI := S.coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (A) (Fin δ.dim → ℂ) S.V) = 1) :
    HasCompactRealFormPairing (P := P) X := by
  have hi := (inCoordinates_simple (P := P.pairCoordinates) R X).mp hs
  have hd' := dual_subquotient_of_dual (κ) P.preservesBracket hS hd
  have ho' := compactType_occurs_in_compactConjugationDual X hr h K δ ho
  obtain ⟨e⟩ := nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
    R.separates R.linearReductivity hi (compactConjugation_dual_simple X hr h hs)
    hx hd' δ.action δ.simple.2 ho ho' hm
  obtain ⟨H, hn⟩ :=
    exists_invariantHermitianForm_of_dualIso (V) (κ) R.separates P.preservesBracket hi e
  exact compactRealFormPairing_of_invariantForm hr h X hs H hn

end ClassicalFPP.ABPTV
