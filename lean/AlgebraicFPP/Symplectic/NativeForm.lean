import AlgebraicFPP.HCInvariant

/-! The given real invariant form on the Harish–Chandra module. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 480000

namespace ClassicalFPP.ABPTV

variable {A₀ g : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A₀ g} (R : P.pairCoordinates.Presentation) (X : HC.{0} R.pair)
  {H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ}

/-- Evaluation of the compact action at real points preserves the given
form. The vector space, infinitesimal action and sesquilinear form are
those of the original Harish–Chandra module. -/
def realInvariantForm (hH : HermitianOn R X H) : InvariantHermitianForm R X := by
  letI : Module ℝ X.obj.V := Module.restrictScalars ℝ ℂ X.obj.V
  letI : IsScalarTower ℝ ℂ X.obj.V := IsScalarTower.restrictScalars ℝ ℂ X.obj.V
  refine ⟨H, hH.2.1.1, ?_, hH.2.1.2.2⟩
  intro k v w
  have e := actAtRealPoint_eq R X (toConv k)
  exact (congrArg₂ (fun x y : X.obj.V ↦ H x y) (e v) (e w)).trans (hH.2.1.2.1 (toConv k) v w)

theorem realInvariantForm_apply (hH : HermitianOn R X H) :
    (realInvariantForm R X hH).toForm = H := rfl

end ClassicalFPP.ABPTV
