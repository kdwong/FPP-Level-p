import SharedGK.Modules.Basic
import AlgebraicFPP.CompactFibreAction
import AlgebraicFPP.RationalProjector
import AlgebraicFPP.TransitionCoefficients
import ClassicalFPP.ExactCompactMultiplicities
import ClassicalFPP.ProductRationalIsotypic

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

variable {A₀ g₀ W : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
    {P : GKCoordinates (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀)} [R : P.Presentation]
    [AddCommGroup W] [Module ℂ W]
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀



variable (K : CompactRealization A₀) (α : RationalRepresentation A₀ W)
    (b : W →ₗ[ℂ] (ℂ ⊗[ℝ] g₀))
    (μ τ : CompactType A₀)
local notation:max "krep" c:max => ((pointRepresentation c).comp K.complexPoints)

/-- The noncompact tangent subrepresentation may be included in
the full adjoint representation before projecting to the detecting type. -/
theorem noncompact_tensor_projection
    (hb : b.rTensor A ∘ₗ α.coact = P.adjoint.coact ∘ₗ b)
    (x : W ⊗[ℂ] (Fin μ.dim → ℂ)) (hx : x ∈ τ.isotypic (directionTensor α μ.action)) :
    TensorProduct.map b LinearMap.id x ∈
      isotypic (krep τ.action) (Representation.tprod (krep P.adjoint) (krep μ.action)) := by
  let f := TensorProduct.map b (LinearMap.id : Module.End ℂ (Fin μ.dim → ℂ))
  have hf : f.rTensor A ∘ₗ (directionTensor α μ.action).coact =
      (directionTensor P.adjoint μ.action).coact ∘ₗ f := by
    apply colinear_of_separatingPoints (fun p : A →ₐ[ℂ] ℂ ↦ p) R.separates
      (c := directionTensor α μ.action) (d := directionTensor P.adjoint μ.action)
    intro p y
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul w u =>
      have hm : atPoint p (directionTensor α μ.action) (w ⊗ₜ[ℂ] u) =
          atPoint p α w ⊗ₜ[ℂ] atPoint p μ.action u := atPoint_tensor p α μ.action w u
      dsimp only [f]
      rw [hm, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearMap.id_apply, ← atPoint_natural p b hb]
      exact (atPoint_tensor p P.adjoint μ.action (b w) u).symm
  have hm := τ.map_mem_isotypic f hf hx
  rw [compactType_isotypic_eq_point_isotypic K.complexPoints K.separating] at hm
  rw [← pointRepresentation_tensor K.complexPoints P.adjoint μ.action]
  exact hm

/-- Nonvanishing of Φ after the projection in (D4) gives the nonzero
matrix coefficient required for the quadratic term in the varying form. -/
theorem adjoint_detection_of_noncompact
    (hb : b.rTensor A ∘ₗ α.coact = P.adjoint.coact ∘ₗ b)
    {E : Type} [AddCommGroup E] [Module ℂ E] (z : Module.Dual ℂ g)
    (r : (Fin μ.dim → ℂ) →ₗ[ℂ] E)
    (h : (scalarDirection (z.comp b) r).comp
      (projectType K τ (directionTensor α μ.action)) ≠ 0) :
    ∃ y : isotypic (krep τ.action) (Representation.tprod (krep P.adjoint) (krep μ.action)),
      TensorProduct.lift (z.smulRight r) y.val ≠ 0 := by
  have he : (TensorProduct.lift (z.smulRight r)).comp
      (TensorProduct.map b LinearMap.id) = scalarDirection (z.comp b) r := by
    apply TensorProduct.ext'
    intro w v
    rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      scalarDirection_tmul, TensorProduct.lift.tmul, LinearMap.smulRight_apply,
      LinearMap.smul_apply, LinearMap.comp_apply]
  by_contra! hn
  apply h
  apply LinearMap.ext
  intro x
  let y := projectType K τ (directionTensor α μ.action) x
  rw [LinearMap.comp_apply, ← he]
  exact hn ⟨_,noncompact_tensor_projection K α b μ τ hb y (projectType_mem K τ _ x)⟩

end ClassicalFPP.SectionThree
