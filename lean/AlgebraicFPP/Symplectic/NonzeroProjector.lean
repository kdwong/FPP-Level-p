import AlgebraicFPP.Symplectic.LocalBicone
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! A summand detected by a nonzero finite-dimensional map. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.Representations

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {X : Representations.{0} P}


/-- The image of a nonzero linear map from a finite-dimensional space
has a nonzero projection onto an irreducible direct summand. -/
theorem LocallyFiniteSum.nonzero_projector (hX : X.LocallyFiniteSum)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (φ : V →ₗ[ℂ] X.V) (hφ : φ ≠ 0) :
    ∃ (m : ℕ) (U : Fin m → Representations.{0} P) (b : Bicone U) (e : X ≅ b.pt),
      (∀ k, (U k).IsIrreducible) ∧
      ∃ i, (linearMap (e.hom ≫ b.π i ≫ b.ι i ≫ e.inv)).comp φ ≠ 0 := by
  obtain ⟨m, U, b, e, hi, hf⟩ := hX.fixes_map φ
  refine ⟨m, U, b, e, hi, ?_⟩
  by_contra! hz
  apply hφ
  refine hf.symm.trans ?_
  apply LinearMap.ext
  intro v
  let ev : (X ⟶ X) →+ X.V :=
    { toFun := fun f ↦ linearMap f (φ v)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  change ev (∑ i, e.hom ≫ b.π i ≫ b.ι i ≫ e.inv) = 0
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ LinearMap.congr_fun (hz i) v

end ClassicalFPP.Representations
