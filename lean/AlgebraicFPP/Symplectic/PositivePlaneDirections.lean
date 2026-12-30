import SharedGK.Modules.Basic
import ClassicalFPP.OrdinaryDiscretePlaneTensorForm

noncomputable section

open Module Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct PiTensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.OrdinaryInduction.DiscretePlaneTensorRealization

open SectionFour.RealPlane

attribute [local instance] LieRing.ofAssociativeRing

variable {B g I : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [Fintype I] [DecidableEq I]
  {P : GKCoordinates B g} [P.Presentation] {X : Representations P}
  {plane : I → g →ₗ⁅ℂ⁆ planeLie}
  {compact : I → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
  {chi : GroupLike ℂ B}
  (R : DiscretePlaneTensorRealization X (fun _ ↦ 2) plane compact chi)

include R in
/-- A quadratic twist preserves the positive tensor form. Skew adjointness
on each plane suffices on any given family of real directions. -/
theorem positive_of_quadratic_twist {Y : Type*} (d : Y → g)
    (hχ : (chi : B) ^ 2 = 1)
    (hd : ∀ y i v w, planeDiscretePairing 2 (planeDiscreteLieAction 2 (plane i (d y)) v) w +
      planeDiscretePairing 2 v (planeDiscreteLieAction 2 (plane i (d y)) w) = 0) :
    ∃ b : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ,
      b.IsSymm ∧ (∀ v ≠ 0, 0 < (b v v).re) ∧
      (∀ p : B →ₐ[ℂ] ℂ,
        (∀ i v w, planeDiscretePairing 2
          (atPoint (p.comp (compact i).toAlgHom) (planeDiscreteRationalCompact 2 (by decide)) v)
          (atPoint (p.comp (compact i).toAlgHom) (planeDiscreteRationalCompact 2 (by decide)) w) =
          planeDiscretePairing 2 v w) →
        ∀ v w, b (atPoint p X.coaction v) (atPoint p X.coaction w) = b v w) ∧
      ∀ y v w, b (X.action (d y) v) w + b v (X.action (d y) w) = 0 := by
  obtain ⟨b, hs, hp, _, hK, hL⟩ := R.exists_positiveForm_of_plane_forms (fun _ ↦ by decide)
  refine ⟨b,hs,hp,?_,fun y ↦ hL (d y) (hd y)⟩
  intro p he
  refine hK p ?_ he
  have h := congrArg p hχ
  rw [map_pow,map_one,sq_eq_one_iff] at h
  rcases h with h | h <;> simp [h]

end ClassicalFPP.OrdinaryInduction.DiscretePlaneTensorRealization
