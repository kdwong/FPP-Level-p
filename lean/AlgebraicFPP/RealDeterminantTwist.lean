import SharedGK.Modules.Basic
import ClassicalFPP.SectionNineTwist

/-! The determinant twist of a module induced from the identity component. -/
noncomputable section
open Langlands.HarishChandra
set_option autoImplicit false
set_option maxHeartbeats 390000
namespace ClassicalFPP.SectionNine
namespace TwoComponents

variable {V W G : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Group G]

private def changeSign (W : Type) [AddCommGroup W] [Module ℂ W] :
    (W × W) ≃ₗ[ℂ] (W × W) where
  toFun z := (z.1,-z.2)
  invFun z := (z.1,-z.2)
  left_inv z := by simp
  right_inv z := by simp
  map_add' x y := by ext <;> simp [neg_add,add_comm]
  map_smul' c x := by ext <;> simp

private theorem through_projection (p : V →ₗ[ℂ] W) (T : V →ₗ[ℂ] V) (e : V ≃ₗ[ℂ] V)
    (s : ℂ) (he : ∀ v, p (e v) = s • p v)
    (ht : ∀ v, p v = 0 → p (T v) = 0) (v : V) :
    p (T (e v)) = s • p (T v) := by
  have h := ht (e v - s • v) (by rw [map_sub,he,map_smul,sub_self])
  rw [map_sub,map_smul,map_sub,map_smul] at h
  exact sub_eq_zero.mp h

/-- The sign on the second summand commutes with every operator
preserving the two kernels and anticommutes with the reflection. -/
theorem reflection_sign (ρ : Representation ℂ G V) (r : G) (hr : r * r = 1)
    (p : V →ₗ[ℂ] W) (he : Function.Bijective fun v ↦ (p v,p (ρ r v))) :
    ∃ e : V ≃ₗ[ℂ] V, (∀ v, e (ρ r v) = -ρ r (e v)) ∧
      ∀ T : V →ₗ[ℂ] V, (∀ v, p v = 0 → p (T v) = 0) →
        (∀ v, p (ρ r v) = 0 → p (ρ r (T v)) = 0) → ∀ v, e (T v) = T (e v) := by
  let q := p.comp (ρ r)
  let b := LinearEquiv.ofBijective (p.prod q) he
  let e := (b.trans (changeSign W)).trans b.symm
  have hb (v : V) : b (e v) = (p v,-q v) := b.apply_symm_apply _
  have h₁ (v : V) : p (e v) = p v := congrArg Prod.fst (hb v)
  have h₂ (v : V) : q (e v) = -q v := congrArg Prod.snd (hb v)
  have hq (v : V) : q (ρ r v) = p v := by
    change p (ρ r (ρ r v)) = _
    rw [← Module.End.mul_apply,← map_mul,hr,map_one]
    rfl
  refine ⟨e,?_,?_⟩
  · intro v
    apply he.1
    refine Prod.ext ?_ ?_
    · change p (e (ρ r v)) = p (-ρ r (e v))
      rw [h₁,map_neg]
      exact (neg_eq_iff_eq_neg.mpr (h₂ v)).symm
    · change q (e (ρ r v)) = q (-ρ r (e v))
      rw [h₂,hq,map_neg,hq,h₁]
  · intro T ht ht' v
    apply he.1
    refine Prod.ext ?_ ?_
    · change p (e (T v)) = p (T (e v))
      rw [h₁,through_projection p T e 1 (by simpa using h₁) ht,one_smul]
    · change q (e (T v)) = q (T (e v))
      rw [h₂,through_projection q T e (-1) (by simpa using h₂) ht',neg_one_smul]

end TwoComponents
end ClassicalFPP.SectionNine
