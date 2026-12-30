import AlgebraicFPP.GeneratedInvariants
import AlgebraicFPP.RationalLieComplement

/-! Infinitesimal fixed vectors in quotient representations. -/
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

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

variable (U : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)))
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (hr : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
  (hc : ∀ x : ℂ ⊗[ℝ] A, x * x = x → x = 0 ∨ x = 1)
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V)
  (F : V →ₗ[ℂ] W)
  (R : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A) → Module.End ℂ W)
  (he : letI := c; ∀ D v, F (lieAction V D v) = R D (F v))

include hA hr hc he in
/-- The fixed-vector test passes to any infinitesimal image of a
rational module. A stable complement to the kernel gives the lift. -/
theorem tangent_fixed_image (y : W) (hy : y ∈ LinearMap.range F)
    (h : ∀ D ∈ U, R D y = 0)
    (E : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] coordinate U)) :
    R (coordinateTangentMap (restrict U) E) y = 0 := by
  letI := c
  have hk : ∀ (D : AlgebraicGroupLieAlgebra ℂ (B)) v, v ∈ LinearMap.ker F →
      lieAction V D v ∈ LinearMap.ker F := by
    intro D v hv
    rw [LinearMap.mem_ker,he,LinearMap.mem_ker.mp hv,map_zero]
  obtain ⟨T,hT,ht⟩ := ABPTV.lie_stable_complement hA hr hc (LinearMap.ker F) hk
  obtain ⟨z,rfl⟩ := hy
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp
    (show z ∈ LinearMap.ker F ⊔ T by rw [hT.sup_eq_top]; trivial)
  rw [map_add,LinearMap.mem_ker.mp ha,zero_add] at h ⊢
  have hb' (D) (hD : D ∈ U) : lieAction V D b = 0 := by
    have hv : lieAction V D b ∈ LinearMap.ker F ⊓ T :=
      ⟨LinearMap.mem_ker.mpr ((he D b).trans (h D hD)),ht D b hb⟩
    rwa [hT.inf_eq_bot,Submodule.mem_bot] at hv
  rw [← he,tangent_fixed U c b hb' E,map_zero]

end ClassicalFPP.CompactFactor
