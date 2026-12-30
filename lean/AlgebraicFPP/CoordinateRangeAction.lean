import AlgebraicFPP.ComoduleDescent

/-! Stability of the space of vectors defined over a quotient group. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open TauCeti.Comodule
variable {A B U V : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- The product of two matrix coefficients defined on the quotient
is again defined on the quotient. -/
theorem tensor_in_coordinate_range (φ : A →ₐc[ℂ] B)
    (x : U ⊗[ℂ] A) (v : V ⊗[ℂ] B)
    (hv : v ∈ LinearMap.range (φ.toCoalgHom.toLinearMap.lTensor V)) :
    tensorCombine ((φ.toCoalgHom.toLinearMap.lTensor U x) ⊗ₜ[ℂ] v) ∈
      LinearMap.range (φ.toCoalgHom.toLinearMap.lTensor (U ⊗[ℂ] V)) := by
  obtain ⟨y,rfl⟩ := hv
  refine ⟨tensorCombine (x ⊗ₜ[ℂ] y),?_⟩
  have h : φ.toAlgHom.toLinearMap = φ.toCoalgHom.toLinearMap := by
    ext a
    rfl
  simpa only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.lTensor_def,h] using
    LinearMap.congr_fun (lTensor_comp_tensorCombine (M := U) (N := V) φ.toAlgHom) (x ⊗ₜ[ℂ] y)

/-- An equivariant action of a representation defined on the quotient
preserves the subspace of vectors whose coefficients descend. -/
theorem action_in_coordinate_range (φ : A →ₐc[ℂ] B)
    (c : TauCeti.Comodule ℂ A U) (d : TauCeti.Comodule ℂ B V)
    (f : letI := corestrictRationalComodule φ.toCoalgHom c
         letI := d
         letI := tensor ℂ B U V
         Hom ℂ B (U ⊗[ℂ] V) V)
    (x : U) (v : V)
    (hv : d.coact v ∈ LinearMap.range (φ.toCoalgHom.toLinearMap.lTensor V)) :
    d.coact (f (x ⊗ₜ[ℂ] v)) ∈ LinearMap.range (φ.toCoalgHom.toLinearMap.lTensor V) := by
  letI := corestrictRationalComodule φ.toCoalgHom c
  letI := d
  letI := tensor ℂ B U V
  have h : (tensor ℂ B U V).coact (x ⊗ₜ[ℂ] v) ∈
      LinearMap.range (φ.toCoalgHom.toLinearMap.lTensor (U ⊗[ℂ] V)) := by
    change tensorCoact (R := ℂ) (C := B) (x ⊗ₜ[ℂ] v) ∈ _
    rw [tensorCoact_tmul]
    exact tensor_in_coordinate_range φ (c.coact x) (d.coact v) hv
  obtain ⟨t,ht⟩ := h
  refine ⟨f.toLinearMap.rTensor A t,?_⟩
  rw [LinearMap.lTensor_rTensor_comm,ht]
  exact f.map_coact_apply _

end ClassicalFPP.CompactFactor
