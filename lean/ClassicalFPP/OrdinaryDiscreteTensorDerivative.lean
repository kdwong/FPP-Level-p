import SharedGK.Modules.Basic
import ClassicalFPP.OrdinaryDiscretePlaneTensorForm
import ClassicalFPP.SectionFourOrdinarySchemeProjectiveAction

/-! Differentiation of the normalized action on the span of the plane tensors. -/

noncomputable section

open Module Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct PiTensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.DiscretePlaneTensorRealization

open SectionFour.RealPlane
attribute [local instance] LieRing.ofAssociativeRing

variable {B g I : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [Fintype I] [DecidableEq I]
  {P : GKCoordinates B g} [P.Presentation] {X : Representations P} {k : I → ℕ}
  {plane : I → g →ₗ⁅ℂ⁆ planeLie}
  {compact : I → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
  {chi : GroupLike ℂ B}
  (R : DiscretePlaneTensorRealization X k plane compact chi)

local notation "M" => ⨂[ℂ] _i : I, planeDiscreteCarrier
local notation "tensor" => PiTensorProduct.tprod ℂ (s := fun _ : I ↦ planeDiscreteCarrier)
local notation "v[" u "]" => (fun i ↦ planeDiscreteBasis ((u : I → Bool × ℕ) i).1 (u i).2)

/-- It suffices to know the derivative on decomposable tensors. -/
theorem normalized_tensor_derivative {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (A : g) (c : ℂ) (a : X.V →ₗ[ℂ] V) (σ : ℝ → Module.End ℂ V)
    (ψ : (M) → V) (ha : ∀ u, a (R.tensorEquiv u) = ψ u)
    (hd : ∀ w : I → planeDiscreteCarrier,
      HasDerivAt (fun t ↦ σ t (ψ (tensor w)))
        (c • ψ (tensor w) + ∑ i, ψ (tensor
          (Function.update w i (planeDiscreteLieAction (k i) (plane i A) (w i))))) 0)
    (x : X.V) :
    HasDerivAt (fun t ↦ σ t (a x)) (a (X.action A x + c • x)) 0 := by
  let D := X.action A + c • LinearMap.id
  have hmem : x ∈ Submodule.span ℂ (Set.range R.basis) := by
    rw [R.basis.span_eq]
    exact Submodule.mem_top
  change HasDerivAt (fun t ↦ σ t (a x)) (a (D x)) 0
  induction hmem using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨u, rfl⟩ := hv
    have hu : a (R.basis u) = ψ (tensor v[u]) := by
      rw [← R.tensorEquiv_basis u]
      exact ha _
    change HasDerivAt (fun t ↦ σ t (a (R.basis u)))
      (a (X.action A (R.basis u) + c • R.basis u)) 0
    simp only [map_add, map_smul, R.action_basis_as_tensor, map_sum, ha, hu]
    rw [add_comm]
    exact hd v[u]
  | zero => simpa only [map_zero] using (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : V)))
  | add x y _ _ hx hy =>
    simp only [map_add]
    exact hx.add hy
  | smul z x _ hx =>
    simp only [map_smul]
    exact hx.const_smul z

end ClassicalFPP.OrdinaryInduction.DiscretePlaneTensorRealization
