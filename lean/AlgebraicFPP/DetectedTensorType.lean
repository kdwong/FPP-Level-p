import SharedGK.Modules.Basic
import AlgebraicFPP.NoncompactProjection

noncomputable section

set_option quotPrecheck false

open CategoryTheory Representation TauCeti.Comodule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.HarishChandra
set_option maxHeartbeats 760000
set_option maxRecDepth 2900

open ABPTV
open scoped Classical


variable {A₀ W E : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup E] [Module ℂ E]
local notation "A" => ℂ ⊗[ℝ] A₀

/-- Nonvanishing on the projection to a compact type places it
in the indicated tensor product, with the factors in the order
used to define the first level. -/
theorem occurs_of_tensor_detection (K : CompactRealization A₀)
    (μ τ : CompactType A₀) (α : RationalRepresentation A₀ W)
    (φ : (W ⊗[ℂ] (Fin μ.dim → ℂ)) →ₗ[ℂ] E)
    (h : φ.comp (projectType K τ (directionTensor α μ.action)) ≠ 0) :
    τ.Occurs (directionTensor μ.action α) := by
  let σ := TensorProduct.comm ℂ W (Fin μ.dim → ℂ)
  have he : σ.toLinearMap.rTensor A ∘ₗ (directionTensor α μ.action).coact =
      (directionTensor μ.action α).coact ∘ₗ σ.toLinearMap := by
    apply colinear_of_separatingPoints (fun p : A →ₐ[ℂ] ℂ ↦ p) K.algebraicPoints
      (c := directionTensor α μ.action) (d := directionTensor μ.action α)
    intro p x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul w u =>
      have hw : atPoint p (directionTensor α μ.action) (w ⊗ₜ[ℂ] u) =
          atPoint p α w ⊗ₜ[ℂ] atPoint p μ.action u := atPoint_tensor p α μ.action w u
      rw [hw]
      exact (atPoint_tensor p μ.action α u w).symm
  by_contra hn
  apply h
  apply LinearMap.ext
  intro x
  have hm := τ.map_mem_isotypic σ.toLinearMap he (projectType_mem K τ (directionTensor α μ.action) x)
  rw [τ.isotypic_eq_bot_of_absent _ hn] at hm
  have hy : σ (projectType K τ (directionTensor α μ.action) x) = 0 := hm
  have hz := σ.injective (hy.trans (map_zero σ).symm)
  rw [LinearMap.comp_apply,hz,map_zero,LinearMap.zero_apply]

end ClassicalFPP.SectionThree
