import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneAdjointColumn
import AlgebraicFPP.OrdinaryStabilizer

/-! The ordinary stabilizer as a matrix centralizer. -/
noncomputable section
open Module Matrix LieAlgebra Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups WithConv
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven.PlaneEnd
attribute [local instance 100] LieRing.ofAssociativeRing

namespace PlaneRotation
open RationalComodule CompactFactor TauCeti.Comodule
variable {B g J : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [Fintype J] [DecidableEq J]
    {P : GKCoordinates B g} (R : P.Presentation)
    (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1)
    (c : TauCeti.Comodule ℂ B (J → ℂ))
    (L : g →ₗ⁅ℂ⁆ Matrix J J ℂ)
    (hd : ∀ D, deriv c D = L (P.inclusion D))

local notation "r₁" X:arg => rationalStabilizerRestriction P.adjoint X
local notation "Gp" D:arg => WithConv (D →ₐ[ℂ] ℂ)

include R hc hd in
theorem fixes_iff (hi : Function.Injective L) (X : g)
    (k : Gp B) (hk : (array c k)ᵀ * array c k = 1) :
    (∃ j, pointPullback (r₁ X) j = k) ↔ ⁅L X,array c k⁆ = 0 := by
  have h (v : B →ₐ[ℂ] ℂ) :
      (∃ j, pointPullback (r₁ X) j = toConv v) ↔ atPoint v P.adjoint X = X := by
    rw [← rationalStabilizerIdeal_le_ker_iff_atPoint,←rationalStabilizerRestriction_kernel]
    constructor
    · rintro ⟨j,he⟩ a ha
      change (r₁ X) a = 0 at ha
      change v a = 0
      exact (AlgHom.congr_fun (congrArg WithConv.ofConv he) a).symm.trans
        ((congrArg j.ofConv ha).trans (map_zero j.ofConv))
    intro h'
    have hs := rationalStabilizerRestriction_surjective P.adjoint X
    exact ⟨toConv ((r₁ X).toAlgHom.liftOfSurjective hs v h'),
      WithConv.ext (AlgHom.liftOfSurjective_comp _ hs _ h')⟩
  refine (h k.ofConv).trans ?_
  have e := PlaneRotation.adjoint R hc c L hd k X
  rw [Ring.lie_def,sub_eq_zero,←e]
  constructor
  · intro hx
    rw [hx]
  intro hx
  apply hi
  simpa only [Matrix.mul_assoc,mul_eq_one_comm.mp hk,Matrix.mul_one] using
    congrArg (fun Z ↦ Z * (array c k)ᵀ) hx.symm

#print axioms fixes_iff
end PlaneRotation
end ClassicalFPP.OrdinaryGrading
