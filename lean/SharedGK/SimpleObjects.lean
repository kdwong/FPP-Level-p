import ClassicalFPP.PairTensor

noncomputable section

open WithConv Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A rational representation restricted to algebraic points is locally finite. -/
theorem rationalRestriction_locallyFinite
    {C K M : Type*} [CommRing C] [HopfAlgebra ℂ C] [Group K]
    [AddCommGroup M] [Module ℂ M] (d : TauCeti.Comodule ℂ C M)
    (ε : K →* WithConv (C →ₐ[ℂ] ℂ)) :
    IsLocallyFinite ((pointRepresentation d).comp ε) := by
  let _ := d
  intro m
  obtain ⟨S, hS, hm⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_mem (R := ℂ) (C := C) m
  let T : Subrepresentation ((pointRepresentation d).comp ε) :=
    ⟨S.toSubmodule, fun k x hx => by
      have h := atPoint_natural (ε k).ofConv S.subtype.toLinearMap S.subtype.map_coact ⟨x, hx⟩
      change atPoint (ε k).ofConv d x ∈ S
      change atPoint (ε k).ofConv d x =
        (atPoint (ε k).ofConv S.instComodule (⟨x, hx⟩ : S)).val at h
      rw [h]
      exact (atPoint (ε k).ofConv S.instComodule (⟨x, hx⟩ : S)).property⟩
  exact ⟨T, hm, hS⟩

namespace GKModule

variable {C g K : Type*} [CommRing C] [HopfAlgebra ℂ C] [Group K]
  [LieRing g] [LieAlgebra ℂ g] {P : PairCoordinates C g}

/-- Simple joint actions are finitely generated over the enveloping algebra.
A separating family suffices, so this also applies to products and restrictions. -/
theorem finite_of_simple (X : GKModule P) (ε : K →* WithConv (C →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)
    (h : X.IsIrreducible) : IsFinitelyGeneratedLieAction X.action := by
  let ρ := (pointRepresentation X.coaction).comp ε
  let := X.coaction
  let := h.1
  let : IsSimpleModule (jointActionAlgebra ρ X.action) X.V := by
    apply (isSimpleModule_jointActionModule_iff ρ X.action).mpr
    intro S hK hL
    let T := subcomoduleOfSeparatingPoints (fun k ↦ (ε k).ofConv) hε X.coaction S hK
    exact (h.2 T hL).imp (congrArg TauCeti.Subcomodule.toSubmodule)
      (congrArg TauCeti.Subcomodule.toSubmodule)
  have he : jointActionModuleLieHom ρ X.action X.V = X.action := by ext Y v; rfl
  rw [← he]
  exact isFinitelyGeneratedLieAction_jointActionModuleLieHom_of_simple ρ X.action
    (fun k Y ↦ ⟨atPoint (ε k).ofConv P.adjoint Y, LinearMap.ext (X.atPoint_action (ε k).ofConv Y)⟩)
    (by
      rw [algebraActionRepresentation_jointActionCompactHom]
      exact rationalRestriction_locallyFinite X.coaction ε)

end GKModule
end ClassicalFPP
