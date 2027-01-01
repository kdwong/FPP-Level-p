import SharedGK.Modules.Basic
import ClassicalFPP.SectionSixCircleFrame

/-! Lifting a simultaneous weight vector through a quotient of a subspace of a diagonal module. -/
noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 540000
namespace ClassicalFPP.SectionSix

variable {U V Y J : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Y] [Module ℂ Y]

theorem lift_joint_weight (b : Basis J ℂ V) (j : U →ₗ[ℂ] V) (hj : Function.Injective j)
    (p : U →ₗ[ℂ] Y) {y : Y} (hy : y ∈ LinearMap.range p) :
    ∃ u, p u = y ∧ ∀ (D : Module.End ℂ U) (r : ℂ),
      (∀ i, ∃ c : ℂ, ∀ v, b.repr (j (D v)) i = c * b.repr (j v) i) →
      (∀ v, p v = y → p (D v) = r • y) → D u = r • u := by
  let P (n : ℕ) := ∃ v, p v = y ∧ (b.repr (j v)).support.card = n
  have hP : ∃ n, P n := by
    obtain ⟨v,hv⟩ := hy
    exact ⟨_,v,hv,rfl⟩
  obtain ⟨u,hu,hn⟩ := Nat.find_spec hP
  refine ⟨u,hu,?_⟩
  intro D r hd hp
  apply hj
  apply b.repr.injective
  ext i
  obtain ⟨c,hc⟩ := hd i
  rw [hc,map_smul,map_smul,Finsupp.smul_apply,smul_eq_mul]
  by_cases he : b.repr (j u) i = 0
  · rw [he,mul_zero,mul_zero]
  by_cases hcr : r = c
  · rw [hcr]
  let v := (r - c)⁻¹ • (D u - c • u)
  have hv : p v = y := by
    unfold v
    rw [map_smul,map_sub,map_smul,hu,hp u hu,← sub_smul,inv_smul_smul₀ (sub_ne_zero.mpr hcr)]
  have hvj (i : J) : b.repr (j v) i =
      (r - c)⁻¹ * (b.repr (j (D u)) i - c * b.repr (j u) i) := by
    simp only [v,map_smul,map_sub,Finsupp.smul_apply,Finsupp.sub_apply,smul_eq_mul]
  have hlt : (b.repr (j v)).support ⊂ (b.repr (j u)).support := by
    constructor
    · intro l hl
      rw [Finsupp.mem_support_iff] at hl ⊢
      intro hz
      obtain ⟨d,hd'⟩ := hd l
      exact hl (by rw [hvj,hd',hz,mul_zero,mul_zero,sub_self,mul_zero])
    · intro h
      have h' := h (Finsupp.mem_support_iff.mpr he)
      exact (Finsupp.mem_support_iff.mp h') (by rw [hvj,hc,sub_self,mul_zero])
  have hm := Nat.find_min' hP (show P (b.repr (j v)).support.card from ⟨v,hv,rfl⟩)
  exact (not_lt.mpr (hn.symm ▸ hm) (Finset.card_lt_card hlt)).elim

#print axioms lift_joint_weight
end ClassicalFPP.SectionSix
