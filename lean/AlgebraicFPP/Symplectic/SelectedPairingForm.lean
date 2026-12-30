import SharedGK.Modules.Basic
import Batteries.Tactic.OpenPrivate
import AlgebraicFPP.Symplectic.SelectedImageForm
import ClassicalFPP.RationalCompactForms
/-! Restriction of an opposite pairing to a simple quotient with a prescribed compact type. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 4096

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing
open private selectedCompactMultiplicity from AlgebraicFPP.Symplectic.QuaternionicSelectedLong

theorem form_of_selected_pairing {L C K D : Type} [LieRing L] [LieAlgebra ℝ L]
    [CommRing C] [HopfAlgebra ℂ C] [Group K]
    [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    {P : GKCoordinates C (ℂ ⊗[ℝ] L)} [P.Presentation]
    (ε : K →* WithConv (C →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily (fun k ↦ (ε k).ofConv))
    (hred : IsLinearlyReductive.{0} C)
    (hc : ∀ a : C, Continuous (fun k ↦ (ε k).ofConv a))
    (c : TauCeti.Comodule ℂ C D)
    (hirr : letI := c
      Nontrivial D ∧ ∀ T : TauCeti.Subcomodule ℂ C D, T = ⊥ ∨ T = ⊤)
    {X Z : Representations.{0} P}
    (hopp : Nonempty (OrdinaryKnappSteinOppositePairing P ε X Z))
    (Q : Representations.{0} P)
    (hm : selectedCompactMultiplicity c X = 1)
    (hQ : Q.IsIrreducible)
    (hocc : ClassicalFPP.Occurs ((pointRepresentation c).comp ε) ((pointRepresentation Q.coaction).comp ε))
    (himage : ∃ A : X ⟶ Z, Nonempty (Representations.intertwinerImage A ≅ Q)) :
    ∃ H : Q.V →ₗ⋆[ℂ] Q.V →ₗ[ℂ] ℂ,
      H.IsSymm ∧ H.Nondegenerate ∧
      (∀ k z z', H (((pointRepresentation Q.coaction).comp ε) k z)
        (((pointRepresentation Q.coaction).comp ε) k z') = H z z') ∧
      ∀ C z z', H (lift ℂ Q.action C z) z' =
        H z (lift ℂ Q.action (complexEnvelopingAdjoint L C) z') := by
  letI := restriction_irreducible ε hε c hirr
  obtain ⟨p, hp, hi, hpos⟩ := exists_positive_invariant_form_of_compactPoints ε hc c
  exact form_of_selected_compact_line (P := P) ε hε hred c p hp hpos hi
    X Z Q hm hQ hocc hopp himage

end ClassicalFPP.SectionFive
