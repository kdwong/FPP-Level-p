import ClassicalFPP.SectionFiveQuaternionicFamilyTransport
import ClassicalFPP.SectionFiveInductionMultiplicity
import ClassicalFPP.InjectiveCorestriction
import ClassicalFPP.RationalComoduleCorestrictionSubmodule

/-! Inverse changes of compact and Lie coordinates and the comparison
of evaluation maps on joint modules. -/

noncomputable section
open CategoryTheory LieAlgebra Representation
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

variable {A B g h : Type}
  [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (P : PairCoordinates A g) (Q : PairCoordinates B h)
  (φ : A →ₐc[ℂ] B) (ψ : B →ₐc[ℂ] A)
  (i : h →ₗ⁅ℂ⁆ g) (j : g →ₗ⁅ℂ⁆ h)
  (hi : i.comp Q.inclusion = (coordinateRestrictedPair P φ).inclusion)
  (ha : (i.toLinearMap.rTensor B).comp Q.adjoint.coact =
    (coordinateRestrictedPair P φ).adjoint.coact.comp i.toLinearMap)
  (hj : j.comp P.inclusion = (coordinateRestrictedPair Q ψ).inclusion)
  (hb : (j.toLinearMap.rTensor A).comp P.adjoint.coact =
    (coordinateRestrictedPair Q ψ).adjoint.coact.comp j.toLinearMap)

local notation "𝒯" => GKModule.restrictCompactFunctor (coordinatePairRestriction P φ) ⋙
  GKModule.restrictLieFunctor i hi ha
local notation "𝒰" => GKModule.restrictCompactFunctor (coordinatePairRestriction Q ψ) ⋙
  GKModule.restrictLieFunctor j hj hb

set_option maxHeartbeats 1500000 in
/-- The identity on vectors gives the canonical isomorphism after inverse
changes of compact coordinates and Lie algebra coordinates. -/
def inverseCoordinateRestrictionIso
    (hψφ : ψ.comp φ = BialgHom.id ℂ A) (hij : ∀ z, i (j z) = z)
    (X : GKModule.{0} P) : (𝒰).obj ((𝒯).obj X) ≅ X := by
  let Y := (𝒰).obj ((𝒯).obj X)
  have hCoaction : Y.coaction = X.coaction := by
    change corestrictRationalComodule ψ.toCoalgHom
      (corestrictRationalComodule φ.toCoalgHom X.coaction) = X.coaction
    rw [corestrictRationalComodule_comp, hψφ]
    apply TauCeti.Comodule.ext
    change (TensorProduct.map (LinearMap.id : X.V →ₗ[ℂ] X.V) (LinearMap.id : A →ₗ[ℂ] A)).comp
      X.coaction.coact = X.coaction.coact
    simp only [TensorProduct.map_id, LinearMap.id_comp]
  have hf : Y.Intertwines X LinearMap.id := by
    constructor
    · intro z v
      exact congrArg (fun w ↦ X.action w v) (hij z)
    · exact identity_colinear_of_coaction_eq hCoaction
  have hr : X.Intertwines Y LinearMap.id :=
    ⟨fun z v ↦ (hf.1 z v).symm, identity_colinear_of_coaction_eq hCoaction.symm⟩
  exact ⟨GKModule.ofMap LinearMap.id hf, GKModule.ofMap LinearMap.id hr,
    GKModule.hom_ext rfl, GKModule.hom_ext rfl⟩

set_option maxHeartbeats 2000000 in
/-- Evaluation-preserving morphisms in both directions give an isomorphism
when evaluation distinguishes the identity among endomorphisms. -/
theorem coordinateRestriction_lift_iso
    (hψφ : ψ.comp φ = BialgHom.id ℂ A) (hφψ : φ.comp ψ = BialgHom.id ℂ B)
    (hij : ∀ z, i (j z) = z) (hji : ∀ z, j (i z) = z)
    (X : GKModule.{0} P) (Y : GKModule.{0} Q)
    {D : Type} [AddCommGroup D] [Module ℂ D] (ε : X.V →ₗ[ℂ] D) (η : Y.V →ₗ[ℂ] D)
    (hx : ∀ b : X ⟶ X, (∀ z : X.V, ε (GKModule.linearMap b z) = ε z) → b = 𝟙 X)
    (hy : ∀ b : Y ⟶ Y, (∀ z : Y.V, η (GKModule.linearMap b z) = η z) → b = 𝟙 Y)
    (hf : ∃ f : (𝒯).obj X ⟶ Y, ∀ z : X.V, η (GKModule.linearMap f z) = ε z)
    (hr : ∃ r : (𝒰).obj Y ⟶ X, ∀ z : Y.V, ε (GKModule.linearMap r z) = η z) :
    ∃ e : (𝒯).obj X ≅ Y, ∀ z : X.V, η (GKModule.linearMap e.hom z) = ε z := by
  refine hf.elim fun f he ↦ ?_
  refine hr.elim fun r hd ↦ ?_
  let a := inverseCoordinateRestrictionIso P Q φ ψ i j hi ha hj hb hψφ hij X
  let b := inverseCoordinateRestrictionIso Q P ψ φ j i hj hb hi ha hφψ hji Y
  let k : Y ⟶ (𝒯).obj X := b.inv ≫ (𝒯).map r
  let c : X ⟶ X := a.inv ≫ (𝒰).map f ≫ r
  have h₁ : c = 𝟙 X := hx c fun z ↦ (hd (GKModule.linearMap f z)).trans (he z)
  have h₂ : k ≫ f = 𝟙 Y := hy (k ≫ f) fun z ↦ (he (GKModule.linearMap r z)).trans (hd z)
  have h₃ : f ≫ k = 𝟙 ((𝒯).obj X) :=
    hom_inv_id_of_restriction (𝒰) a f r k
      (coordinateLieRestriction_map_injective (P := Q) (Q := P) ψ j hj hb ((𝒯).obj X)) h₁ h₂
  exact ⟨⟨f, k, h₃, h₂⟩, he⟩

set_option maxHeartbeats 1200000 in
/-- Restriction preserves irreducibility for an injective map of compact
coordinate rings and a surjection on Lie algebras. -/
theorem coordinateRestriction_irreducible (hφ : Function.Injective φ) (hs : Function.Surjective i)
    (X : GKModule.{0} P) (hX : X.IsIrreducible) : ((𝒯).obj X).IsIrreducible := by
  let Y := (𝒯).obj X
  letI := X.coaction
  letI := Y.coaction
  let E := corestrictSubcomoduleOrderIso φ.toCoalgHom hφ X.coaction
  refine ⟨hX.1, ?_⟩
  intro S hS
  let T := E.symm S
  have hStable : ∀ z v, v ∈ T → X.action z v ∈ T := by
    intro z v hv
    obtain ⟨w, rfl⟩ := hs z
    exact hS w v hv
  rcases hX.2 T hStable with hbot | htop
  · exact Or.inl ((E.apply_symm_apply S).symm.trans ((congrArg E hbot).trans E.map_bot))
  · exact Or.inr ((E.apply_symm_apply S).symm.trans ((congrArg E htop).trans E.map_top))

end ClassicalFPP.SectionFive
