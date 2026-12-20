import ClassicalFPP.SectionFourPlaneDiscreteSeriesWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraModules
import TauCeti.Algebra.Lie.UniversalEnveloping.Module

/-! Finite generation of the plane two-string Lie module. -/

noncomputable section

set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The two lowest weight vectors generate the algebraic plane module over
the universal enveloping algebra. -/
theorem planeDiscreteLieAction_finitelyGenerated (k : ℕ) :
    Langlands.RealCoveringGroups.IsFinitelyGeneratedLieAction
      (planeDiscreteLieAction k) := by
  letI : LieRingModule planeLie planeDiscreteCarrier :=
    LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  letI : LieModule ℂ planeLie planeDiscreteCarrier :=
    LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  let U := UniversalEnvelopingAlgebra ℂ planeLie
  letI : Module U planeDiscreteCarrier :=
    TauCeti.UniversalEnvelopingAlgebra.asModule ℂ planeLie planeDiscreteCarrier
  letI : IsScalarTower ℂ U planeDiscreteCarrier :=
    TauCeti.UniversalEnvelopingAlgebra.isScalarTower_asModule
      ℂ planeLie planeDiscreteCarrier
  let S : Set planeDiscreteCarrier :=
    {planeDiscreteBasis true 0, planeDiscreteBasis false 0}
  have hcompat (X : planeLie) (v : planeDiscreteCarrier) :
      (UniversalEnvelopingAlgebra.ι ℂ X : U) • v = ⁅X, v⁆ :=
    TauCeti.UniversalEnvelopingAlgebra.asModule_ι_smul
      ℂ planeLie planeDiscreteCarrier X v
  have hspan : Submodule.span U S = ⊤ := by
    rw [← TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso_lieSpan
      hcompat S]
    have hlie := planeDiscrete_lowest_lieSpan k
    change LieSubmodule.lieSpan ℂ planeLie S = ⊤ at hlie
    rw [hlie]
    exact (TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso
      hcompat).map_top
  have hfinite : Module.Finite U (Submodule.span U S) :=
    Module.Finite.span_of_finite U (by simp [S])
  rw [hspan] at hfinite
  letI := hfinite
  have hV : Module.Finite U planeDiscreteCarrier :=
    Module.Finite.of_surjective (⊤ : Submodule U planeDiscreteCarrier).subtype
      (fun v => ⟨⟨v, Submodule.mem_top⟩, rfl⟩)
  change Module.Finite U planeDiscreteCarrier
  exact hV

end ClassicalFPP.SectionFour.RealPlane
