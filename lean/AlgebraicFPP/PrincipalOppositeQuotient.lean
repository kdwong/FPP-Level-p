import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalTwistOrbit

/-! Passing opposition from one standard quotient to the prescribed constituent. -/
noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix Module SpinClifford Axes Langlands.HarishChandra CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra
set_option quotPrecheck false
open OrdinaryGrading
variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation]
  (K : ABPTV.CompactRealization A)
  {c ε δ : ℕ} {x : Fin c → ℝ} {I : Finset (Fin c)}
  {X : HC.{0} ρP.pair} {μ : CompactType A}
  {S : Ray → Representations.{0} P.pairCoordinates}



open Representations

variable (C : CartanEquivariant P)

theorem twist_across_iso {U V : Representations.{0} P.pairCoordinates}
    (e : U ≅ V) (h : Nonempty (twisted C U ≅ U)) :
    Nonempty (twisted C V ≅ V) := by
  obtain ⟨u⟩ := h
  exact ⟨twistedIso C e.symm ≪≫ u ≪≫ e⟩

theorem opposition_of_quotients {Y : Ray → Representations.{0} P.pairCoordinates}
    (hY : ∀ t, (Y t).IsIrreducible)
    (hr : ∀ t, IsSubquotient (Y t) (S t))
    (hμ : ∀ t, μ.Occurs (Y t).coaction)
    (hu : Nonempty (twisted C (Y origin) ≅ Y origin) →
      ∀ t, Nonempty (twisted C (Y t) ≅ Y t)) :
    OddOpposition (P := P) K x I ε δ X μ S := by
  intro J _ hs hsub ho hm _ _
  have e (t : Ray) : Nonempty (ABPTV.inCoordinates ρP (J t) ≅ Y t) :=
    nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
      ρP.separates K.linearlyReductive ((ABPTV.inCoordinates_simple ρP (J t)).mp (hs t))
      (hY t) (hsub t) (hr t) μ.action μ.simple.2 (ho t) (hμ t) (hm t)
  refine split_of_twist K C (fun t ↦ ABPTV.inCoordinates ρP (J t)) ?_
  intro h t
  exact twist_across_iso C (Classical.choice (e t)).symm
    (hu (twist_across_iso C (Classical.choice (e origin)) h) t)

#print axioms opposition_of_quotients
end ClassicalFPP.SectionSeven
