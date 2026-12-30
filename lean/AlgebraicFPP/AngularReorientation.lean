import SharedGK.Modules.Basic
import AlgebraicFPP.AngularPartialOrder
import AlgebraicFPP.AngularSigns
import AlgebraicFPP.AngularCoefficient

/-! Comparison of ordinary inductions via two regular gradings. -/

noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

namespace ClassicalFPP.OrdinaryInduction.Angular
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (C : PositiveCartan g) (U : C.h) (hu : ∀ j : C.h.root, (j.val U).re ≠ 0)
  {A B B' : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [CommRing B'] [HopfAlgebra ℂ B'] (P : GKCoordinates A g) [P.Presentation]
  (r : A →ₐ[ℂ] B) {W : Type} [AddCommGroup W] [Module ℂ W] (d : TauCeti.Comodule ℂ B W)
  (r' : A →ₐ[ℂ] B') {W' : Type} [AddCommGroup W'] [Module ℂ W'] (d' : TauCeti.Comodule ℂ B' W')
  (e : W ≃ₗ[ℂ] W') {θ : g ≃ₗ⁅ℂ⁆ g}

theorem varies_id : Varies C (LinearMap.id : Dual ℂ C.h →ₗ[ℂ] Dual ℂ C.h) := by
  intro i
  refine ⟨root C i, ?_⟩
  change root C i (coroot C i) ≠ 0
  rw [root_coroot]
  norm_num

/-- For generic Cartan character, two universal evaluations with
identified compact coefficients represent isomorphic modules. -/
theorem generic_reoriented_iso
    (hr : SameImage r r') (he : Identifies r d r' d' e)
    (hg : AngularRoots C P r θ) :
    Generic (fun μ : Dual ℂ C.h ↦
      ∀ (X Y : Representations.{0} P) (f : X.V →ₗ[ℂ] W) (f' : Y.V →ₗ[ℂ] W'),
        Represents (Chamber P r d C.h (μ + C.rho) (positive C C.positiveElement)) X f →
        Represents (Chamber P r' d' C.h (μ + (show Dual ℂ C.h from (reorient C U hu).rho)) (positive C U)) Y f' →
        Nonempty (X ≅ Y)) := by
  have hg' := crossable_of_angular C P r LinearMap.id hg (varies_id C) (inversions C U)
  apply (partial_chamber C P r d LinearMap.id (inversions C U) U
    (positive_signed C U hu) hg').mono
  intro μ hμ X Y f f' hf hf'
  rw [half_reorient] at hf'
  exact hμ.iso hf (represents_chamber_equiv r d C.h r' d' e hr he _ _ hf')

end ClassicalFPP.OrdinaryInduction.Angular
