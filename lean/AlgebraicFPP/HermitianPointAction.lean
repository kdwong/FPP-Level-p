import SharedGK.Modules.Basic
import SharedGK.HermitianForms.Hermitian
import AlgebraicFPP.HCObject
import ClassicalFPP.GoodRangeUnitaryReflection

/-! Conjugation on the compact group and invariant forms in a presentation. -/
noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace GKCoordinates.Presentation
variable {A l : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A l} (R : P.Presentation) (γ : PairConjugation P)

/-- Complex conjugation on the group in the given presentation of a real pair. -/
def conjugatedPoint : R.K ≃* R.K :=
  (R.pointsEquiv.trans γ.coordinate.pointEquiv).trans R.pointsEquiv.symm

theorem point_conjugatedPoint (k : R.K) :
    R.point (R.conjugatedPoint γ k) = (γ.coordinate.point (toConv (R.point k))).ofConv :=
  congrArg WithConv.ofConv (R.pointsEquiv.apply_symm_apply (γ.coordinate.point (R.pointsEquiv k)))

theorem conjugatedPoint_adjoint (k : R.K) (x : l) :
    γ.lie (R.pair.adjoint k x) = R.pair.adjoint (R.conjugatedPoint γ k) (γ.lie x) := by
  rw [← R.adjoint, ← R.adjoint]
  change γ.lie (atPoint (R.point k) P.adjoint x) =
    atPoint (R.point (R.conjugatedPoint γ k)) P.adjoint (γ.lie x)
  rw [R.point_conjugatedPoint]
  exact γ.adjoint (toConv (R.point k)) x

variable (Z : HC.{0} R.pair)

/-- Compact invariance over the complex numbers involves conjugation of
the group element acting on the first argument. -/
theorem compact_hermitian_iff (H : Z.obj.V →ₗ⋆[ℂ] Z.obj.V →ₗ[ℂ] ℂ) :
    (∀ (p : WithConv (A →ₐ[ℂ] ℂ)) v w,
      H (atPoint (γ.coordinate.point p).ofConv (inCoordinates R Z).coaction v)
        (atPoint p.ofConv (inCoordinates R Z).coaction w) = H v w) ↔
    (∀ k v w, H (Z.obj.compactAction (R.conjugatedPoint γ k) v)
      (Z.obj.compactAction k w) = H v w) := by
  have he (k : R.K) (v : Z.obj.V) :
      atPoint (R.point k) (inCoordinates R Z).coaction v = Z.obj.compactAction k v := by
    rw [← R.action_apply, inCoordinates_compact]
  constructor
  · intro h k v w
    rw [← he,← he,R.point_conjugatedPoint]
    exact h (toConv (R.point k)) v w
  · intro h p v w
    obtain ⟨k,rfl⟩ := R.pointsEquiv.surjective p
    change H (atPoint (γ.coordinate.point (toConv (R.point k))).ofConv (inCoordinates R Z).coaction v)
      (atPoint (R.point k) (inCoordinates R Z).coaction w) = H v w
    rw [← R.point_conjugatedPoint,he,he]
    exact h k v w

end GKCoordinates.Presentation
end ClassicalFPP
