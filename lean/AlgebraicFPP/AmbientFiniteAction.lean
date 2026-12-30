import SharedGK.Modules.Basic
import AlgebraicFPP.InvariantDifferentialPullback
import ClassicalFPP.InvariantCoefficientDifferentials

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open CompactFactor SectionTen Langlands.LinearAlgebraicGroups
variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  {j : AlgebraicGroupLieAlgebra ℂ B → AlgebraicGroupLieAlgebra ℂ A}
  {a x : A} {b y : B}

open TauCeti.Comodule
variable {C V : Type} [CommRing C] [HopfAlgebra ℂ C]
  [AddCommGroup V] [Module ℂ V]

private theorem derivative_coefficient [TauCeti.Comodule ℂ C V]
    (D : AlgebraicGroupLieAlgebra ℂ C) (φ : Module.Dual ℂ V) (v : V) :
    D.val (matrixCoefficient (C := C) φ v) =
      matrixCoefficient (C := C) φ (lieAction V D v) := by
  rw [← invariantDifferentialAction_ι, matrixCoefficient_invariantDifferential,
    UniversalEnvelopingAlgebra.lift_ι_apply]

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]

/-- A regular function on the original group, restricted to the compact
group and evaluated in a second rational realization of the infinitesimal
action, has the same invariant derivatives at the identity. -/
theorem matching_coefficient [TauCeti.Comodule ℂ C V] [TauCeti.Comodule ℂ B V]
    (r : C →ₐc[ℂ] A) (φ : Module.Dual ℂ V) (v : V)
    (h : ∀ D, lieAction (B := B) V D =
      lieAction (B := C) V (coordinateTangentMap r (j D))) :
    Matches j (r (matrixCoefficient (C := C) φ v)) (matrixCoefficient (C := B) φ v) := by
  apply matches_of_family (fun w ↦ r (matrixCoefficient (C := C) φ w))
    (fun w ↦ matrixCoefficient (C := B) φ w) _ _ v
  · intro w
    rw [CoalgHomClass.counit_comp_apply,counit_matrixCoefficient,counit_matrixCoefficient]
  · intro D w
    refine ⟨lieAction V D w,?_,derivative_coefficient D φ w⟩
    rw [← coordinate_derivation,derivative_coefficient,h]

/-- It suffices to integrate the restrictions to the compact Lie algebra
of finite-dimensional rational representations of the ambient group. -/
theorem matching_of_finite (r : C →ₐc[ℂ] A) (hr : Function.Surjective r)
    (h : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      [TauCeti.Comodule ℂ C W],
      ∃ t : TauCeti.Comodule ℂ B W, letI := t
      ∀ D, lieAction (B := B) W D =
        lieAction (B := C) W (coordinateTangentMap r (j D))) :
    ∀ a : A, ∃ b : B, Matches j a b := by
  intro a
  obtain ⟨x,rfl⟩ := hr a
  obtain ⟨S,hS,hx⟩ :=
    TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem (k := ℂ) x
  letI : Module.Finite ℂ S.toSubmodule := hS
  let N := S.toRegularSubcomodule
  letI : Module.Finite ℂ N := S.toRegularSubcomodule_finite
  let v : N := ⟨x,hx⟩
  obtain ⟨t,ht⟩ := h N
  letI := t
  let φ := (Coalgebra.counit (R := ℂ) (A := C)).comp (SMulMemClass.subtype N)
  refine ⟨matrixCoefficient (C := B) φ v,?_⟩
  have hv := matching_coefficient (j := j) r φ v ht
  unfold φ at hv
  rw [matrixCoefficient_counit_comp_subtype N] at hv
  exact hv

end InvariantDifferentials
end ABPTV
end ClassicalFPP
