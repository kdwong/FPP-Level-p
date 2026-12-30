import SharedGK.Modules.Basic
import ClassicalFPP.RationalComoduleProduct
import ClassicalFPP.RationalComoduleExact
import ClassicalFPP.EnvelopingCoaction

/-! Rational stability of common centralizers of fixed adjoint vectors. -/

noncomputable section

open LieAlgebra TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ClassicalFPP.RationalComodule

attribute [local instance] LieRing.ofAssociativeRing

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]
  (c : TauCeti.Comodule ℂ B g)
  (hbr : EnvelopingCoaction.PreservesBracket c)

include hbr

/-- The adjoint map of a rationally fixed vector is a morphism of
rational comodules. -/
def fixedAdjointHom (Y : g) (hY : c.coact Y = Y ⊗ₜ[ℂ] (1 : B)) :
    letI := c
    TauCeti.Comodule.Hom ℂ B g g := by
  letI := c
  refine ⟨LieAlgebra.ad ℂ g Y, ?_⟩
  apply LinearMap.ext
  intro X
  have h := hbr Y X
  rw [hY] at h
  change ((LieAlgebra.ad ℂ g Y).rTensor B) (c.coact X) = c.coact ⁅Y, X⁆
  rw [h]
  induction c.coact X using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
  | tmul Z b =>
    simp only [tensorCombine_tmul_tmul, LinearMap.rTensor_tmul,
      TensorProduct.lift.tmul, one_mul]
    rfl

/-- The simultaneous centralizer of two rationally fixed vectors carries
the restricted rational adjoint coaction. -/
def jointCentralizer (Y Z : g)
    (hY : c.coact Y = Y ⊗ₜ[ℂ] (1 : B))
    (hZ : c.coact Z = Z ⊗ₜ[ℂ] (1 : B)) :
    letI := c
    TauCeti.Subcomodule ℂ B g := by
  letI := c
  let F := productLift c c (fixedAdjointHom c hbr Y hY)
    (fixedAdjointHom c hbr Z hZ)
  letI := product c c
  exact kernel F

/-- Membership in the rational common centralizer is exactly simultaneous
commutation with its two defining vectors. -/
theorem mem_jointCentralizer (Y Z X : g)
    (hY : c.coact Y = Y ⊗ₜ[ℂ] (1 : B))
    (hZ : c.coact Z = Z ⊗ₜ[ℂ] (1 : B)) :
    X ∈ jointCentralizer c hbr Y Z hY hZ ↔
      ⁅Y, X⁆ = 0 ∧ ⁅Z, X⁆ = 0 := by
  change (LieAlgebra.ad ℂ g Y X, LieAlgebra.ad ℂ g Z X) = 0 ↔ _
  simp

end ClassicalFPP.RationalComodule
