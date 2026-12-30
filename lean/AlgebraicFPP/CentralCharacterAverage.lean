import SharedGK.Modules.Basic
import AlgebraicFPP.CentralCharacterSpace

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory
attribute [local instance 100] LieRing.ofAssociativeRing
namespace ABPTV
variable {K g ι : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]

namespace CentralFamily
variable {P : HarishChandraPair K g} (c : CentralFamily P ι) (χ : ι → ℂ)

variable [Group ι] [Fintype ι]
  (hm : ∀ s t, c.point (s*t) = c.point s * c.point t)
  (hχ : ∀ s t, χ (s*t) = χ s * χ t)
  (hn : ∀ t, χ t ≠ 0)

/-- The weighted average over a finite central subgroup. -/
def average (X : GK.{0} P) : Module.End ℂ X.V :=
  (Fintype.card ι : ℂ)⁻¹ • ∑ t : ι, (χ t)⁻¹ • X.compactAction (c.point t)

theorem average_apply (X : GK.{0} P) (v : X.V) :
    c.average χ X v = (Fintype.card ι : ℂ)⁻¹ •
      ∑ t : ι, (χ t)⁻¹ • X.compactAction (c.point t) v := by
  simp only [average,LinearMap.smul_apply,LinearMap.sum_apply]

include hm hχ hn in
theorem average_mem (X : GK.{0} P) (v : X.V) :
    c.average χ X v ∈ c.space χ X := by
  intro s
  rw [average_apply,map_smul,map_sum,smul_comm (χ s) (Fintype.card ι : ℂ)⁻¹]
  apply congrArg ((Fintype.card ι : ℂ)⁻¹ • ·)
  rw [Finset.smul_sum]
  let f (t : ι) := χ s • (χ t)⁻¹ • X.compactAction (c.point t) v
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft s) f)
  apply Finset.sum_congr rfl
  intro t _
  change _ = χ s • (χ (s*t))⁻¹ • X.compactAction (c.point (s*t)) v
  rw [map_smul,hm,hχ,map_mul,Module.End.mul_apply,mul_inv,← smul_smul,
    smul_inv_smul₀ (hn s)]

include hn in
theorem average_on_space (X : GK.{0} P) (v : X.V) (hv : v ∈ c.space χ X) :
    c.average χ X v = v := by
  have hc : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he (t : ι) : (χ t)⁻¹ • X.compactAction (c.point t) v = v := by
    rw [hv t,inv_smul_smul₀ (hn t)]
  rw [average_apply]
  simp only [he,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ hc]

/-- Equivariance for the compact group and the Lie algebra. -/
def endomorphism (X : GK.{0} P) : X ⟶ X :=
  GK.ofLinear (c.average χ X) (by
    intro k v
    rw [average_apply,average_apply,map_smul,map_sum]
    apply congrArg ((Fintype.card ι : ℂ)⁻¹ • ·)
    apply Finset.sum_congr rfl
    intro t _
    rw [map_smul,← Module.End.mul_apply,← map_mul,c.central,map_mul,Module.End.mul_apply])
    (by
    intro x v
    rw [average_apply,average_apply,map_smul,map_sum]
    apply congrArg ((Fintype.card ι : ℂ)⁻¹ • ·)
    apply Finset.sum_congr rfl
    intro t _
    rw [map_smul,X.isGK.2.1,c.adjoint])

theorem average_map {X Y : GK.{0} P} (f : X ⟶ Y) (v : X.V) :
    c.average χ Y (GK.linear f v) = GK.linear f (c.average χ X v) := by
  rw [average_apply,average_apply,map_smul,map_sum]
  apply congrArg ((Fintype.card ι : ℂ)⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro t _
  rw [map_smul,GK.group f]

end CentralFamily
end ABPTV
end ClassicalFPP
