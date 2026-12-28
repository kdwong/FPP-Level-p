import ClassicalFPP.SelectedConstituentInvariantMultiplicity
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {T : Type v} [AddCommGroup T] [Module ℂ T]
  (c : TauCeti.Comodule ℂ A T) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hA : AlgebraicPointsSeparate A)

local notation "K" => fixedEnvelopingSubalgebra P.adjoint hP
local notation:max "ρ" X:arg => UniversalEnvelopingAlgebra.lift ℂ (Representations.action X)

variable [FiniteDimensional ℂ T] [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]

end ClassicalFPP.Representations

namespace ClassicalFPP.ABPTV.BottomLayerSubquotient

open Representations

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)
  (X : Langlands.HarishChandra.HC.{u} ρX.pair) (Z : Representations.{u} Q.leviPair)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "K" => fixedEnvelopingSubalgebra P.adjoint P.preservesBracket

/-- An equivariant comparison of the prescribed compact multiplicity
spaces identifies the realized quotient with the specified ambient module. -/
theorem nonempty_of_invariantMultiplicityMap_hc
    (E : FiniteCoalgebraDecomposition A) (δ : CompactType A₀)
    (Y : Representations.{u} P.pairCoordinates) (hY : Y.IsIrreducible) (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (hsub : Representations.IsSubquotient Y (Q.rightCohomologicalInduction Q.degree Z))
    (q : letI := δ.action; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction; letI := Y.coaction
      Hom ℂ A (Fin δ.dim → ℂ) X.obj.V →ₗ[ℂ] Hom ℂ A (Fin δ.dim → ℂ) Y.V)
    (hq : ∃ f, q f ≠ 0)
    (h : ∀ (a : K) f,
      q (fixedEnveloping_compactHomEnd δ.action P.preservesBracket C.ambientPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) a f) =
        fixedEnveloping_compactHomEnd δ.action P.preservesBracket C.ambientPoints Y a (q f)) :
    Nonempty (ABPTV.BottomLayerSubquotient Q Z X) := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  obtain ⟨e⟩ := nonempty_iso_of_invariantMultiplicityMap (X := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)) (Y := Y)
    δ.action P.preservesBracket
    C.ambientPoints E C.ambientConnected hX hY q hq h
  obtain ⟨N, i, p, hi, hp⟩ := hsub
  exact ⟨⟨N, i, p ≫ e.inv, hi, (surjective_of_epi e.inv).comp hp⟩⟩

end ClassicalFPP.ABPTV.BottomLayerSubquotient
