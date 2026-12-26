import SharedGK.Representations
import SharedGK.Actions
import ClassicalFPP.PairCategory

/-! Morphisms of Harish–Chandra pairs' representations. -/

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups

namespace ClassicalFPP.GKModule

universe u
variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : PairCoordinates A g} (R : P.toGKCoordinates.Presentation)
  (X Y : GKModule.{u} P)

/-- A linear map is a morphism precisely when it intertwines both actions. -/
theorem intertwines_iff (f : X.V →ₗ[ℂ] Y.V) :
    X.Intertwines Y f ↔
      (∀ k v, f (R.action X.coaction k v) = R.action Y.coaction k (f v)) ∧
      (∀ Z v, f (X.action Z v) = Y.action Z (f v)) := by
  rw [← R.colinear_iff]
  exact ⟨fun h ↦ ⟨h.2.symm, h.1⟩, fun h ↦ ⟨h.2, h.1.symm⟩⟩

/-- Isomorphisms in the linear category are exactly isomorphisms of
joint representations. -/
theorem nonempty_iso_iff :
    Nonempty (X ≅ Y) ↔ (X.joint R).IsIsomorphic (Y.joint R) := by
  constructor
  · rintro ⟨e⟩
    let i : X.V ≃ₗ[ℂ] Y.V :=
      { linearMap e.hom with
        invFun := linearMap e.inv
        left_inv := fun v ↦ congrArg (fun f : X ⟶ X ↦ linearMap f v) e.hom_inv_id
        right_inv := fun v ↦ congrArg (fun f : Y ⟶ Y ↦ linearMap f v) e.inv_hom_id }
    exact ⟨i, (intertwines_iff R X Y _).mp (morphism_intertwines e.hom)⟩
  rintro ⟨i, hi⟩
  exact ⟨isoOfLinearEquiv i ((intertwines_iff R X Y _).mpr hi)⟩

end ClassicalFPP.GKModule
