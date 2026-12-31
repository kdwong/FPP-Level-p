import SharedGK.Modules.Basic
import AlgebraicFPP.CompactRayConstituents
import AlgebraicFPP.SpinOrdinaryFamily
import AlgebraicFPP.SpinChamberInduction

/-! Selection along a deformation with an admissible inducing coefficient.
The coefficient can be infinite dimensional. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 640000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix Module Langlands.HarishChandra CategoryTheory LieAlgebra OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  (K : ABPTV.CompactRealization A) [MeasurableSpace K.K] [BorelSpace K.K]
  {μ : CompactType A}

variable {S : Ray → Representations.{0} P.pairCoordinates}
  (hP : P.AdjointDefinedOverReal)
  (C : CompactAction K.complexPoints (P.pairCoordinatesConjugation hP) S)
  {X : HC.{0} ρ.pair}

local notation "obj" => ABPTV.inCoordinates (P := P.pairCoordinates) ρ

include C in
theorem admissible_constituents
    (hf : ∀ t, FiniteTypeMultiplicities (S t).coaction)
    (hs : Simple X) (hsub : Representations.IsSubquotient (obj X) (S origin))
    (ho : μ.Occurs (obj X).coaction) :
    ∃ J : Ray → HC.{0} ρ.pair, J origin = X ∧ (∀ t, Simple (J t)) ∧
      (∀ t, Representations.IsSubquotient (obj (J t)) (S t)) ∧
      ∀ t, μ.Occurs (obj (J t)).coaction := by
  have h₀ : Occurs (typeAt K.complexPoints μ) (compactAt K.complexPoints (S origin)) :=
    occurs_in_source K.complexPoints K.separating K.regular μ hsub ho
  have pick (t : Ray) : ∃ Y : HC.{0} ρ.pair, (t = origin → Y = X) ∧ Simple Y ∧
      Representations.IsSubquotient (obj Y) (S t) ∧ μ.Occurs (obj Y).coaction := by
    by_cases ht : t = origin
    · subst t
      exact ⟨X,fun _ ↦ rfl,hs,hsub,ho⟩
    have hμ := (compactType_occurs_iff_point_occurs K.complexPoints K.separating μ
      (S t).coaction).mpr (occurs_target_equiv (C.E t) h₀)
    obtain ⟨U,hu,hU,hocc⟩ :=
      (S t).simple_subquotient_of_occurs ρ.separates μ hμ
    have hh := Representations.harishChandra_of_simple_subquotient hu hU (hf t)
    let Y : HC.{0} ρ.pair := ⟨U,U.isHC_iff.mpr hh⟩
    exact ⟨Y,fun h ↦ (ht h).elim,(ABPTV.inCoordinates_simple ρ Y).mpr hu,hU,hocc⟩
  choose J he hJ hq ho' using pick
  exact ⟨J,he origin rfl,hJ,hq,ho'⟩

include C in
theorem selected_family
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (hf : ∀ t, FiniteTypeMultiplicities (S t).coaction)
    (hs : Simple X) (hsub : Representations.IsSubquotient (obj X) (S origin))
    (ho : μ.Occurs (obj X).coaction)
    (W : PositiveCartan (ℂ ⊗[ℝ] g))
    (hc : ∀ t (U : Representations.{0} P.pairCoordinates),
      Representations.IsSubquotient U (S t) → W.HasRealInfinitesimalCharacter U.action) :
    ∃ (J : Ray → HC.{0} ρ.pair) (F : Family P K.complexPoints S (fun t ↦ obj (J t)) μ),
      J origin = X ∧ F.action = C := by
  obtain ⟨J,he,hJ,hq,ho'⟩ := admissible_constituents K hP C hf hs hsub ho
  have ha t := hc t _ (hq t)
  exact ⟨J,⟨hP,fun t ↦ hermitianCriterionAt_of_statement (P := P) hP K.real_separating
      h24 (J t) W (hJ t) (ha t),C,K.separating,K.regular,fun k ↦ ⟨(K.point k).ofConv,rfl⟩,
    fun t ↦ (ABPTV.inCoordinates_simple ρ (J t)).mp (hJ t),
    fun t ↦ ABPTV.inCoordinates_hc ρ (J t),hq,ho',fun t ↦ ⟨W,ha t⟩⟩,he,rfl⟩

#print axioms selected_family
end ClassicalFPP.SectionSeven
