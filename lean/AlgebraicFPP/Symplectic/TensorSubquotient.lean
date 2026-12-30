import AlgebraicFPP.Symplectic.DirectSummandSubquotient
import SharedGK.RationalRepresentations.SeparatingPoints

/-! Descent of subquotients through a tensor factor with trivial action. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem tensor_coordinates_finite {ι : Type*} (b : Module.Basis ι ℂ W) (v : V ⊗[ℂ] W) :
    ∃ s : Finset ι, ∀ i ∉ s, LinearMap.tensorComponent (b.coord i) v = 0 := by
  induction v using TensorProduct.induction_on with
  | zero => exact ⟨∅,fun _ _ ↦ map_zero _⟩
  | tmul v w =>
    refine ⟨(b.repr w).support,fun i hi ↦ ?_⟩
    have he : b.coord i w = 0 := Finsupp.notMem_support_iff.mp hi
    rw [LinearMap.tensorComponent_tmul,he,zero_smul]
  | add u v hu hv =>
    obtain ⟨s,hs⟩ := hu
    obtain ⟨t,ht⟩ := hv
    refine ⟨s ∪ t,fun i hi ↦ ?_⟩
    rw [map_add,hs i (fun h ↦ hi (Finset.mem_union_left _ h)),
      ht i (fun h ↦ hi (Finset.mem_union_right _ h)),zero_add]

theorem tensor_coordinate_action (a : Module.End ℂ V) (φ : W →ₗ[ℂ] ℂ)
    (v : V ⊗[ℂ] W) :
    LinearMap.tensorComponent φ (a.rTensor W v) = a (LinearMap.tensorComponent φ v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul v w => rw [LinearMap.rTensor_tmul,LinearMap.tensorComponent_tmul,
      LinearMap.tensorComponent_tmul,map_smul]

universe u
variable {B g U : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  [AddCommGroup U] [Module ℂ U]

theorem subquotient_of_tensor_embedding
    (M Y : Representations.{u} P) (hp : AlgebraicPointsSeparate B)
    (hc : ∀ x : B, x * x = x → x = 0 ∨ x = 1) (hi : Y.IsIrreducible)
    (d : g → Module.End ℂ U)
    (E : U →ₗ[ℂ] M.V ⊗[ℂ] W) (hE : Function.Injective E)
    (hL : ∀ x u, E (d x u) = (M.action x).rTensor W (E u))
    (q : U →ₗ[ℂ] Y.V) (hq : ∀ x u, q (d x u) = Y.action x (q u))
    (hn : ∃ u, q u ≠ 0) :
    IsSubquotient Y M := by
  let b := Module.Free.chooseBasis ℂ W
  let c (i) : U →ₗ[ℂ] M.V := (LinearMap.tensorComponent (b.coord i)).comp E
  refine M.subquotient_of_components Y hp hc hi d c ?_
    (fun u ↦ tensor_coordinates_finite b (E u)) ?_ q hq hn
  · intro u hu
    apply hE
    rw [map_zero]
    apply tensor_eq_of_separating_functionals b.coord
    · intro v w h
      exact b.repr.injective (Finsupp.ext h)
    intro i
    rw [map_zero]
    exact hu i
  intro i x u
  change LinearMap.tensorComponent (b.coord i) (E (d x u)) = _
  rw [hL]
  exact tensor_coordinate_action (M.action x) (b.coord i) (E u)

end ClassicalFPP.Representations
