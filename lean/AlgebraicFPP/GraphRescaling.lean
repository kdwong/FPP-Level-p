import AlgebraicFPP.OrthogonalProductGraph
import ClassicalFPP.IsotropicRescaling

/-! Returning from orthonormal coordinates to an isotropic basis in the
defining representation. -/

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

open IsotropicRescaling Module Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A J V : Type} [CommRing A] [HopfAlgebra ℝ A]
    [Fintype J] [DecidableEq J] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V) (b : Basis J ℂ V) (w : J → ℂˣ)
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)

theorem tangentMatrix_unitsSMul (t : 𝔨) :
    rescale w (tangentMatrix d (b.unitsSMul w) t) = tangentMatrix d b t := by
  have hh (u : J → ℂˣ) : tangentMatrix d (b.unitsSMul u⁻¹) t =
      rescale u (tangentMatrix d b t) := by
    letI := d
    ext i j
    simp only [tangentMatrix,rescale_apply,LinearMap.toMatrix_apply,
      Basis.repr_unitsSMul,Basis.unitsSMul_apply,Pi.inv_apply,inv_inv,
      Units.smul_def,map_smul,Finsupp.smul_apply,smul_eq_mul,ratio,div_eq_mul_inv,Units.val_mul]
    ring
  have he := hh w⁻¹
  rw [inv_inv] at he
  rw [he]
  simpa only [inv_inv] using rescale_cancel w⁻¹ (tangentMatrix d b t)

theorem tangentMatrix_rescale_iff (t : 𝔨) (X : Matrix J J ℂ) :
    tangentMatrix d (b.unitsSMul w) t = X ↔ tangentMatrix d b t = rescale w X := by
  rw [← tangentMatrix_unitsSMul d b w t]
  exact (Function.LeftInverse.injective (show Function.LeftInverse (rescale w⁻¹) (rescale w)
    from rescale_cancel w)).eq_iff.symm

theorem tangentMatrix_bijective_unitsSMul (h : Function.Bijective (tangentMatrix d b)) :
    Function.Bijective (tangentMatrix d (b.unitsSMul w)) := by
  constructor
  · intro t u he
    apply h.1
    rw [← tangentMatrix_unitsSMul d b w t,← tangentMatrix_unitsSMul d b w u,he]
  intro X
  obtain ⟨t,ht⟩ := h.2 (rescale w X)
  exact ⟨t,(tangentMatrix_rescale_iff d b w t X).mpr ht⟩

end ClassicalFPP.CompactFactor
