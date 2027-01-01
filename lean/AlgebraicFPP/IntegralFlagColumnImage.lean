import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagLift
import ClassicalFPP.SectionSixRankOne

/-! The upper bound on the circle weight is inherited by every image of the compact type. -/
noncomputable section
open Module Representation
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 580000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSix.IntegralDatum

variable {R : IntegralDatum} {K U : Type} [Group K] [AddCommGroup U] [Module ℂ U]
  {α : Representation ℂ K R.LargeSpace} {ρ : Representation ℂ K R.SmallSpace}
  {τ : Representation ℂ K U}

def InColumns (α : Representation ℂ K R.LargeSpace) (ρ : Representation ℂ K R.SmallSpace)
    (τ : Representation ℂ K U) : Prop :=
  ∃ n, ∃ j : τ.IntertwiningMap (α.tprod (R.columnRepresentation ρ n)), Function.Injective j

namespace CircleFrame

variable (F : CircleFrame α ρ) {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (p : U →ₗ[ℂ] Y)

/-- We record the nonzero Fourier coefficient chosen on the other discrete planes. -/
def OtherWeights (τ : Representation ℂ K U) (S : Finset (Fin R.r)) : Prop :=
  ∀ i ∈ S, ∃ m : ℤ, R.l i ≤ m ∧ ∀ v, p (τ (F.circle (some i)) v) = F.unit ^ m • p v

theorem monomial_of_image (h : InColumns (R := R) α ρ τ) {S : Finset (Fin R.r)}
    (ho : F.OtherWeights p τ S) {y : Y} (hy : y ∈ LinearMap.range p) (hn : y ≠ 0) {t : ℕ}
    (ht : ∀ u, p u = y → p (τ (F.circle none) u) = F.unit ^ (t : ℤ) • y) :
    Nonempty (R.CircleMonomial S t) := by
  obtain ⟨n,j,hj⟩ := h
  obtain ⟨x,hx,hw⟩ := lift_joint_weight (F.tensorBasis n) j.toLinearMap hj p hy
  have hd (l) (i) : ∃ c : ℂ, ∀ v, (F.tensorBasis n).repr (j.toLinearMap (τ (F.circle l) v)) i =
      c * (F.tensorBasis n).repr (j.toLinearMap v) i := by
    refine ⟨F.unit ^ F.weight l i,fun v ↦ ?_⟩
    change (F.tensorBasis n).coord i (j (τ (F.circle l) v)) = _
    rw [j.isIntertwining]
    exact diagonal_coordinate (F.tensorBasis n) _ _ (F.diagonal l) i (j v)
  apply F.monomial j hj
  refine ⟨x,fun hz ↦ hn (hx.symm.trans (hz ▸ map_zero p)),hw _ _ (hd none) ht,?_⟩
  intro i hi
  obtain ⟨m,hm,he⟩ := ho i hi
  exact ⟨m,hm,hw _ _ (hd (some i)) (fun z hz ↦ by rw [he,hz])⟩

#print axioms monomial_of_image
end CircleFrame
end ClassicalFPP.SectionSix.IntegralDatum
