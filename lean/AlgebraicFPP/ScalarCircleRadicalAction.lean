import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleRadical

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory
attribute [local instance 100] LieRing.ofAssociativeRing
namespace ABPTV
variable {K J g l : Type} [Group K] [Group J] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]


namespace ScalarCircle

namespace DeterminantPair
variable {H : HarishChandraPair K g} {Q : HarishChandraPair J l} {n : ℕ}
  (D : DeterminantPair H Q n)

variable [NeZero n] {U V : LieSubalgebra ℂ g}

variable {h : H.Stable U} {b : H.Stable V} (π : h.Projection b)

theorem radical_lie (x : D.enlarged V) :
    (D.radicalEquiv π).conj ((D.projection π).radical.lieAction x) =
      π.radical.lieAction (D.projectLie V x) := by
  apply LinearMap.ext
  intro v
  obtain ⟨y,rfl⟩ := (D.radicalEquiv π).surjective v
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
  apply π.radicalInclusion_injective
  rw [π.radicalInclusion_lie,D.radicalEquiv_val,D.radicalEquiv_val,
    (D.projection π).radicalInclusion_lie,(D.projectLie U).map_lie]
  rfl

theorem radical_compact (k : K) (t : ℂˣ) :
    (D.radicalEquiv π).conj ((D.projection π).radical.compactAction (D.q (k,t))) =
      π.radical.compactAction k := by
  apply LinearMap.ext
  intro v
  obtain ⟨y,rfl⟩ := (D.radicalEquiv π).surjective v
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
  apply π.radicalInclusion_injective
  rw [π.radicalInclusion_compact,D.radicalEquiv_val,D.radicalEquiv_val,
    (D.projection π).radicalInclusion_compact,D.project_adjoint]

theorem radical_trace (x : D.enlarged V) :
    LinearMap.trace ℂ (D.projection π).radical.V ((D.projection π).radical.lieAction x) =
    LinearMap.trace ℂ π.radical.V (π.radical.lieAction (D.projectLie V x)) :=
  (LinearMap.trace_conj' _ (D.radicalEquiv π)).symm.trans
    (congrArg (LinearMap.trace ℂ π.radical.V) (D.radical_lie π x))

/-- The scalar torus contributes no determinant to the normalization. -/
theorem radical_det (k : K) (t : ℂˣ) :
    (D.stable b).pair.group.point (D.q (k,t))
        (GKCoordinates.determinantCoefficient (D.projection π).radical.coaction) =
    b.pair.group.point k (GKCoordinates.determinantCoefficient π.radical.coaction) := by
  have he : (D.radicalEquiv π).conj (atPoint ((D.stable b).pair.group.point (D.q (k,t)))
      (D.projection π).radical.coaction) =
      atPoint (b.pair.group.point k) π.radical.coaction := by
    rw [LinearMap.ext ((D.projection π).radical_evaluation (D.q (k,t))),
      LinearMap.ext (π.radical_evaluation k)]
    exact D.radical_compact π k t
  exact (det_atPoint _ (D.projection π).radical.coaction).symm.trans
    ((LinearMap.det_conj _ (D.radicalEquiv π)).symm.trans
      ((congrArg (fun x : Module.End ℂ π.radical.V ↦ x.det) he).trans
        (det_atPoint _ π.radical.coaction)))

end DeterminantPair
end ScalarCircle
end ABPTV
end ClassicalFPP
