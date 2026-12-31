import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneConstituent
import AlgebraicFPP.PlaneMultiplicity

/-! Multiplicity one in the moving-first order, before identifying
the original constituent. -/
noncomputable section
open CategoryTheory Representation Langlands.HarishChandra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule LieAlgebra Module
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 825000
set_option maxRecDepth 2600
set_option Elab.async false

namespace ClassicalFPP.SectionSeven
open SectionSix SectionFour SectionFive Representations OrdinaryInduction

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  {E : Type} [AddCommGroup E] [Module ℂ E]
  {μ τ : CompactType A} {D : CompactWeightData P}


variable (K : ABPTV.CompactRealization A) [MeasurableSpace K.K] [BorelSpace K.K]
  {r : ℕ} {l : Fin r → ℕ} {I : Finset (Fin r)} {j : Fin r}
  {M : Ray → Representations.{0} P.pairCoordinates}

local notation "obj" => ABPTV.inCoordinates (P := P.pairCoordinates) ρ

/-- The consequence of compact restriction and the ordinary
infinitesimal character calculation on a fixed ray. -/
def SelectedPlaneFamilies (l : Fin r → ℕ) (I : Finset (Fin r)) (j : Fin r)
    (M : Ray → Representations.{0} P.pairCoordinates) (μ τ : CompactType A) : Prop :=
  ∀ X : HC.{0} ρ.pair, Simple X → IsSubquotient (obj X) (M origin) → μ.Occurs (obj X).coaction →
    ∃ (J : Ray → HC.{0} ρ.pair) (F : Family P K.complexPoints M (fun t ↦ obj (J t)) μ),
      J origin = X ∧ PlaneTest l I j (restriction F.action)
        (typeAt K.complexPoints μ) (typeAt K.complexPoints τ)

theorem SelectedPlaneFamilies.multiplicity (H : SelectedPlaneFamilies K l I j M μ τ)
    (hf : FiniteTypeMultiplicities (M origin).coaction)
    (ho : μ.Occurs (M origin).coaction) (hl : ∀ i, 2 ≤ l i) (hj : j ∈ I) :
    finrank ℂ ((typeAt K.complexPoints μ).IntertwiningMap
      (compactAt K.complexPoints (M origin))) = 1 := by
  obtain ⟨U,hu,hU,hocc⟩ := (M origin).simple_subquotient_of_occurs ρ.separates μ ho
  have hh := harishChandra_of_simple_subquotient hu hU hf
  let Y : HC.{0} ρ.pair := ⟨U,U.isHC_iff.mpr hh⟩
  obtain ⟨J,F,_,T⟩ := H Y ((ABPTV.inCoordinates_simple ρ Y).mpr hu) hU hocc
  obtain ⟨f,hf⟩ := F.occurrence
  exact (T.detect hl hj f hf).1

#print axioms SelectedPlaneFamilies.multiplicity
end ClassicalFPP.SectionSeven
