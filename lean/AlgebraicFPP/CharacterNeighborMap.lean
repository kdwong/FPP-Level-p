import SharedGK.Modules.Basic
import ClassicalFPP.CompactTypeDescent
import ClassicalFPP.RationalFirstLevel

/-! Embedding a neighbor of a compact character into the noncompact subspace with the character twist. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule TauCeti.Comodule
open scoped TensorProduct
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  {P : CartanPair A g} (D : CompactWeightData P)
  {μ τ : CompactType A} (b : (Fin μ.dim → ℂ) ≃ₗ[ℂ] ℂ)
  (η : GroupLike ℂ (ℂ ⊗[ℝ] A))
  (hb : ∀ (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) v,
    b (atPoint p μ.action v) = p (η : ℂ ⊗[ℝ] A) * b v)
local notation "A₁" => ℂ ⊗[ℝ] A
local notation "𝔤" => ℂ ⊗[ℝ] g

include hb in
theorem character_neighbor_map (h : D.IsNeighbor μ τ) :
    ∃ f : (Fin τ.dim → ℂ) →ₗ[ℂ] (𝔤), Function.Injective f ∧
      (∀ v, f v ∈ P.p) ∧
      ∀ (p : (A₁) →ₐ[ℂ] ℂ) v,
        f (atPoint p τ.action v) = p (η : A₁) • atPoint p P.adjoint (f v) := by
  letI := P.adjoint
  letI := μ.action
  letI := τ.action
  letI := D.noncompact.instComodule
  let d := TauCeti.Comodule.tensor ℂ (A₁) (Fin μ.dim → ℂ) D.noncompact
  letI := d
  obtain ⟨j,hj⟩ := h
  have hi := simple_hom_injective τ.action d τ.simple.2 j hj
  let e := (b.rTensor D.noncompact).trans (TensorProduct.lid ℂ D.noncompact)
  let L := D.noncompact.toSubmodule.subtype.comp e.toLinearMap
  have ht (u : Fin μ.dim → ℂ) (v : D.noncompact) :
      L (u ⊗ₜ[ℂ] v) = b u • v.val := rfl
  have he (p : (A₁) →ₐ[ℂ] ℂ) (w : (Fin μ.dim → ℂ) ⊗[ℂ] D.noncompact) :
      L (atPoint p d w) = p (η : A₁) • atPoint p P.adjoint (L w) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => rw [map_add,map_add,hu,hv,map_add,map_add,smul_add]
    | tmul u v =>
      rw [show atPoint p d (u ⊗ₜ[ℂ] v) = _ from
        atPoint_tensor p μ.action D.noncompact.instComodule u v,ht,ht,hb,map_smul,mul_smul]
      have hv : (atPoint p D.noncompact.instComodule v).val = atPoint p P.adjoint v.val :=
        (atPoint_natural p D.noncompact.subtype.toLinearMap D.noncompact.subtype.map_coact v).symm
      rw [hv]
  refine ⟨L.comp j.toLinearMap,Subtype.val_injective.comp (e.injective.comp hi),?_,?_⟩
  · intro v
    rw [← D.noncompact_carrier]
    exact (e (j v)).property
  intro p v
  change L (j.toLinearMap (atPoint p τ.action v)) = _
  rw [← atPoint_natural p j.toLinearMap j.map_coact]
  exact he p (j v)

end ClassicalFPP.ABPTV
