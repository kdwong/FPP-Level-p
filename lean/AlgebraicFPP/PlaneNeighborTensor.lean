import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneTensorTop
import ClassicalFPP.SectionSevenCompactNeighbor
import ClassicalFPP.SectionSevenEvaluation
import ClassicalFPP.CompactTypeDescent

/-! The actual neighboring type in the tensor with the adjoint representation. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
open ClassicalFPP.RationalComodule TauCeti.Comodule
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 560000

namespace ClassicalFPP.SectionSeven.LeadingTerm
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g K : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  [ρ : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  [Group K] (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) {μ τ : CompactType A}
local notation "G" => ℂ ⊗[ℝ] g
local notation "V" => Fin μ.dim → ℂ
local notation "W" => Fin τ.dim → ℂ

theorem neighbor_tensor (h : D.IsNeighbor μ τ) :
    ∃ f : (W) →ₗ[ℂ] ((V) ⊗[ℂ] (G)), Function.Injective f ∧
      (∀ X : P.k, ∀ w, act (P.compactRationalAction μ.action X)
        (LieAlgebra.ad ℂ (G) X.val) (f w) = f (P.compactRationalAction τ.action X w)) ∧
      (∀ w, TensorProduct.comm ℂ (V) (G) (f w) ∈
        isotypic (typeAt κ τ) ((adjointAt κ P.pairCoordinates).tprod (typeAt κ μ))) := by
  let _ := P.adjoint
  let _ := μ.action
  let _ := τ.action
  let _ := D.noncompact.instComodule
  obtain ⟨i,hi⟩ := h
  let c := tensor ℂ (ℂ ⊗[ℝ] A) (V) D.noncompact
  have hin := simple_hom_injective τ.action c τ.simple.2 i hi
  let t := tensor ℂ (ℂ ⊗[ℝ] A) (V) (G)
  let f := (Hom.tensorMap (Hom.id ℂ (ℂ ⊗[ℝ] A) (V)) D.noncompact.subtype).comp i
  have hf : Function.Injective f := by
    have hj := Module.Flat.lTensor_preserves_injective_linearMap (M := (V))
      D.noncompact.toSubmodule.subtype Subtype.val_injective
    exact hj.comp hin
  refine ⟨f.toLinearMap,hf,?_,?_⟩
  · intro X w
    let _ := t
    have hc (z : (V) ⊗[ℂ] (G)) :
        act (P.compactRationalAction μ.action X) (LieAlgebra.ad ℂ (G) X.val) z =
          coactComponent (tangentFunctional _ (P.compactTangentEquiv X)) z := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add,map_add,hx,hy]
      | tmul x y =>
        rw [differential_tensor, P.adjoint_differential,P.compactTangentEquiv_inclusion]
        rfl
    exact (hc _).trans (differential_natural (P.compactTangentEquiv X) f w)
  intro w
  let j : (typeAt κ τ).IntertwiningMap ((adjointAt κ P.pairCoordinates).tprod (typeAt κ μ)) :=
    ⟨(TensorProduct.comm ℂ (V) (G)).toLinearMap.comp f.toLinearMap,by
      intro k
      apply LinearMap.ext
      intro u
      let _ := t
      have hc (z : (V) ⊗[ℂ] (G)) :
          TensorProduct.comm ℂ (V) (G) (atPoint (κ k).ofConv t z) =
            ((adjointAt κ P.pairCoordinates).tprod (typeAt κ μ)) k
              (TensorProduct.comm ℂ (V) (G) z) := by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
        | tmul x y =>
          rw [atPoint_tensor,TensorProduct.comm_tmul,TensorProduct.comm_tmul,
            Representation.tprod_apply,TensorProduct.map_tmul]
          rfl
      exact (congrArg (TensorProduct.comm ℂ (V) (G))
        (atPoint_natural (κ k).ofConv f.toLinearMap f.map_coact u).symm).trans (hc (f u))⟩
  exact ⟨j ⊗ₜ[ℂ] w,rfl⟩

#print axioms neighbor_tensor
end ClassicalFPP.SectionSeven.LeadingTerm
