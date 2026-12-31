import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePairedActions

/-! Compact Frobenius reciprocity on the subgroup of positive product
determinant. There is a single reflection, irrespective of the number
of linear blocks. -/
noncomputable section
open Module Representation Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

namespace ClassicalFPP.SectionSeven.ParityTensor
variable {V Y W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup W] [Module ℂ W] {s : End ℂ V} {t : End ℂ Y}


variable {K H : Type} [Group K] [Group H] {χ : K →* ℤˣ} {ψ : H →* ℤˣ}
    {ρ : Representation ℂ K V} {σ : Representation ℂ H Y}
    {F : Type} [AddCommGroup F] [Module ℂ F] {α : Representation ℂ K F}
    {r : K} (R : Reflection χ r)


include R in
theorem extends_on_reflection (f : F →ₗ[ℂ] V)
    (h : ∀ k, χ k = 1 → ∀ v, f (α k v) = ρ k (f v))
    (h₁ : ∀ v, f (α r v) = ρ r (f v)) (k : K) (v : F) :
    f (α k v) = ρ k (f v) := by
  rcases Int.units_eq_one_or (χ k) with hk|hk
  · exact h k hk v
  have e : χ (k * r) = 1 := by rw [map_mul,hk,R.sign,Int.units_mul_self]
  have u := h (k * r) e (α r v)
  rwa [map_mul,map_mul,End.mul_apply,End.mul_apply,h₁,R.twice,R.twice] at u

include R in
theorem split_positive (T : Orientation χ ρ)
    (f : F →ₗ[ℂ] V) (h : ∀ k, χ k = 1 → ∀ v, f (α k v) = ρ k (f v)) :
    ∃ a b : F →ₗ[ℂ] V, (∀ k v, a (α k v) = ρ k (a v)) ∧
      (∀ k v, b (α k v) = ρ k (b v)) ∧
      ∀ v, f v = (2 : ℂ)⁻¹ • (a v + T.op (b v)) := by
  let t := (ρ r).comp (f.comp (α r))
  have ht (k : K) (hk : χ k = 1) (v : F) : t (α k v) = ρ k (t v) := by
    change ρ r (f (α r (α k v))) = ρ k (ρ r (f (α r v)))
    rw [R.commute ρ k,← h _ (R.conj hk),map_mul,map_mul,End.mul_apply,End.mul_apply,R.twice]
  have tr (v : F) : t (α r v) = ρ r (f v) := by
    simp only [t,LinearMap.comp_apply,R.twice]
  have rt (v : F) : ρ r (t v) = f (α r v) := R.twice ρ _
  refine ⟨f + t,T.op.comp (f - t),extends_on_reflection R _ ?_ ?_,
    extends_on_reflection R _ ?_ ?_,?_⟩
  · intro k hk v
    simp only [LinearMap.add_apply,h k hk,ht k hk,map_add]
  · intro v
    rw [LinearMap.add_apply,LinearMap.add_apply,map_add,tr,rt,add_comm]
  · intro k hk v
    simp only [LinearMap.comp_apply,LinearMap.sub_apply,h k hk,ht k hk,← map_sub,T.twist,hk,
      signValue_one,one_smul]
  · intro v
    simp only [LinearMap.comp_apply,LinearMap.sub_apply,tr,← rt v,← map_sub,T.twist,R.sign,
      signValue_neg,neg_one_smul]
    rw [← map_neg,← map_neg,neg_sub]
  intro v
  rw [LinearMap.comp_apply,← End.mul_apply,T.square,End.one_apply,LinearMap.sub_apply,
    LinearMap.add_apply,add_add_sub_cancel,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

#print axioms split_positive
end ClassicalFPP.SectionSeven.ParityTensor
