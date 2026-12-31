import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneTypeLengths

/-! Transfer of compact vectors to their irreducible compact type. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {A₀ : GKCoordinates A g} [hP : A₀.Presentation] {L₀ : GKCoordinates B m} [hM : L₀.Presentation]

namespace PlaneRotation
open PlaneInduction CompactPlane TauCeti.Comodule
variable {r : ℕ} (T : Fin r → AlgebraicGroupLieAlgebra ℂ A)
    {V : Type} [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ A V)
    (J Y : Representations.{0} A₀)

def OccursOnceAndSurvives : Prop :=
  letI := c
  letI := J.coaction
  letI := Y.coaction
  finrank ℂ (Hom ℂ A V J.V) = 1 ∧ ∃ p : Hom ℂ A V Y.V, p ≠ 0

def IsConstituent : Prop :=
  letI := c
  letI := J.coaction
  (∀ W : TauCeti.Subcomodule ℂ A V, W = ⊥ ∨ W = ⊤) ∧
  ∃ i : Hom ℂ A V J.V, i ≠ 0

/-- Multiplicity one and survival for specified irreducible compact types. -/
def PreservesTypes
    (lowest : ∀ {V : Type} [AddCommGroup V] [Module ℂ V], TauCeti.Comodule ℂ A V → Prop) : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (c : TauCeti.Comodule ℂ A V),
    IsConstituent c J → lowest c → OccursOnceAndSurvives c J Y

def tangentAction (D : AlgebraicGroupLieAlgebra ℂ A) : End ℂ V :=
  rowAction c (tangentFunctional A D)

def CompactProjection (p : J.V →ₗ[ℂ] V) : Prop :=
  ∀ D u, tangentAction c D (p u) = p (J.action (A₀.inclusion D) u)

theorem retains_of_types
    {lowest : ∀ {V : Type} [AddCommGroup V] [Module ℂ V], TauCeti.Comodule ℂ A V → Prop}
    (h : PreservesTypes J Y @lowest) {S : J.V → Prop}
    (hs : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
      (c : TauCeti.Comodule ℂ A V), ∀ p : J.V →ₗ[ℂ] V, CompactProjection c J p →
        ∀ u, S u → p u ≠ 0 → lowest c) :
    PlaneProjection.Retains J.V Y.V J.coaction Y.coaction S := by
  let := J.coaction
  let := Y.coaction
  intro V _ _ _ _ c hc hu
  obtain ⟨i,u,hi,hu⟩ := hu
  have hn : i ≠ 0 := fun hz ↦ hi (DFunLike.congr_fun hz u)
  obtain ⟨p,hp⟩ := exists_inner_inverse hP.separates hP.linearReductivity i
  apply h c ⟨hc,i,hn⟩
  refine hs c p.toLinearMap ?_ _ hu ?_
  · intro D v
    rw [J.differential]
    exact differential_natural D p v
  intro he
  exact hi ((hp u).symm.trans ((congrArg i he).trans (map_zero i.toLinearMap)))

#print axioms retains_of_types
end PlaneRotation
end ClassicalFPP.SectionSeven
