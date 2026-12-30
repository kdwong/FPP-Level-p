import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.QuaternionicSelectedLong
import AlgebraicFPP.Symplectic.QuotientPairingForm
import ClassicalFPP.RationalSemisimple
import Batteries.Tactic.OpenPrivate

/-! The Hermitian form on a selected image with a rational compact type of multiplicity one. -/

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

theorem form_of_selected_compact_line {L C K D : Type} [LieRing L] [LieAlgebra ℝ L]
    [CommRing C] [HopfAlgebra ℂ C] [Group K]
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    {P : GKCoordinates C (ℂ ⊗[ℝ] L)} [P.Presentation]
    (ε : K →* WithConv (C →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily (fun k ↦ (ε k).ofConv))
    (hred : IsLinearlyReductive.{0} C)
    (c : TauCeti.Comodule ℂ C D) [IsIrreducible ((pointRepresentation c).comp ε)]
    (p : D →ₗ⋆[ℂ] D →ₗ[ℂ] ℂ) (hp : p.IsSymm) (hpos : ∀ x ≠ 0, 0 < (p x x).re)
    (hpinv : ∀ k x y, p (((pointRepresentation c).comp ε) k x) (((pointRepresentation c).comp ε) k y) = p x y)
    (X Z Q : Representations.{0} P)
    (hm : selectedCompactMultiplicity c X = 1)
    (hQ : Q.IsIrreducible)
    (hocc : ClassicalFPP.Occurs ((pointRepresentation c).comp ε) ((pointRepresentation Q.coaction).comp ε))
    (hpair : Nonempty (OrdinaryKnappSteinOppositePairing P ε X Z))
    (himage : ∃ A : X ⟶ Z, Nonempty (Representations.intertwinerImage A ≅ Q)) :
    ∃ H : Q.V →ₗ⋆[ℂ] Q.V →ₗ[ℂ] ℂ,
      H.IsSymm ∧ H.Nondegenerate ∧
      (∀ k z z', H (((pointRepresentation Q.coaction).comp ε) k z)
        (((pointRepresentation Q.coaction).comp ε) k z') = H z z') ∧
      ∀ C z z', H (lift ℂ Q.action C z) z' =
        H z (lift ℂ Q.action (complexEnvelopingAdjoint L C) z') := by
  letI := restriction_semisimple ε hε hred X.coaction
  exact QuaternionicRay.form_of_opposite_pairing (L := L) ε hε
    ((pointRepresentation c).comp ε) p hp hpos hpinv X Z Q
    ((restrictionHomEquiv ε hε c X.coaction).finrank_eq.symm.trans hm) hQ hocc hpair himage

end ClassicalFPP.SectionFive
