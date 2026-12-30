import AlgebraicFPP.Symplectic.QuaternionicLowestMember
import AlgebraicFPP.Symplectic.QuaternionicPermutedOccurrence
import AlgebraicFPP.Symplectic.QuaternionicPermutedMultiplicity
import ClassicalFPP.SectionFiveQuaternionicOrdinaryLowest
import ClassicalFPP.SectionFiveQuaternionicKnappSteinData
import ClassicalFPP.CompactMultiplicityOneSubquotients

/-! Lowestness and uniqueness in (12) for the chamber of the given representation. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicResidualOrdinaryStandardModule
  quaternionicChamberStandardModule quaternionicChamberDegrees
set_option allowUnsafeReducibility true in
attribute [local irreducible] CartanPair.ordinaryMember OrdinaryInduction.NormalizedData.parameterFunctor

private local instance (s m : ℕ) :
    IsKilling ℝ (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (s m : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie
      (signaturePlaneSign (Fin (s + m)) (Fin s))) := isKilling_complexification
private local instance (s m : ℕ) :
    IsKilling ℂ (originalQuaternionicSymplecticCartanPair (s + m) s).k :=
  originalQuaternionicCompact_isKilling (s + m) s


open CategoryTheory
variable (s m : ℕ) (k : Weight s) (x : Fin s → ℝ)
local notation "P" => originalQuaternionicSymplecticCartanPair (s+m) s
local notation "D" => originalQuaternionicCompactWeightData (s+m) s
local notation "S" => quaternionicResidualOrdinaryStandardModule s m k x


local notation "A₀" => quaternionicCompactProductCoordinateAlgebra (s+m) s
local notation "T" => quaternionicChamberStandardModule s m k x

/-- Simultaneous relabelling and change of real exponents preserve compact occurrence. -/
theorem ordered_chamber_occurs (a : QuaternionicOrdinaryChamber s) (δ : CompactType A₀) :
    δ.Occurs (S).coaction ↔ δ.Occurs (T a).coaction :=
  permuted_compact_occurrence s m a.1 k x (quaternionicChamberExponents a x) δ

/-- No comparison of irreducible constituents between different chambers is needed
for the assertion about compact multiplicities. -/
theorem ordered_chamber_lowest (δ : CompactType A₀)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s+m) s 0 k))
    (hk : Antitone k) (hm : ∀ i, k i ≤ 2*m+1) (a : QuaternionicOrdinaryChamber s) :
    letI := δ.action
    letI := (T a).coaction
    (D).IsLowest (T a).coaction δ ∧
      Module.finrank ℂ (Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin δ.dim → ℂ) (T a).V) = 1 := by
  letI := δ.action
  letI := (T a).coaction
  have h := ordered_chamber_occurs s m k x a
  obtain ⟨ho,ν,hν,hmin⟩ := (quaternionic_standard_lowest_once s m δ k x hδ hk hm).1
  refine ⟨⟨(h δ).mp ho,ν,hν,fun σ ξ hs hξ ↦ hmin σ ξ ((h σ).mpr hs) hξ⟩, ?_⟩
  exact permuted_compact_multiplicity s m a.1 δ k (quaternionicChamberExponents a x) hδ

theorem ordered_chamber_unique (δ : CompactType A₀)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s+m) s 0 k))
    (hk : Antitone k) (hm : ∀ i, k i ≤ 2*m+1) (a : QuaternionicOrdinaryChamber s)
    {J Y : Representations.{0} (P).pairCoordinates}
    (hi : J.IsIrreducible) (hs : J.IsSubquotient (T a)) (ho : δ.Occurs J.coaction)
    (hY : Y.IsIrreducible) (hy : Y.IsSubquotient (T a)) (hyδ : δ.Occurs Y.coaction) :
    Nonempty (J ≅ Y) :=
  Representations.nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
    (quaternionicCompactProductAlgebraicPointsSeparate (s+m) s)
    (quaternionicCompact_isLinearlyReductive (s+m) s) hi hY hs hy
    δ.action δ.simple.2 ho hyδ (ordered_chamber_lowest s m k x δ hδ hk hm a).2

end ClassicalFPP.SectionFive
