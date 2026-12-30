import SharedGK.Modules.Basic

/-! Extending the compact action across the scalar circle. -/
noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV.ScalarCircle

variable {K J V : Type} [Group K] [Group J] [AddCommGroup V] [Module ℂ V]

/-- A representation trivial on the kernel of a surjection descends. -/
theorem descend {U : Type} [Group U] (q : U →* J) (hq : Function.Surjective q)
    (ρ : Representation ℂ U V) (h : ∀ u, q u = 1 → ρ u = 1) :
    ∃ σ : Representation ℂ J V, ∀ u, σ (q u) = ρ u := by
  choose s hs using hq
  have he {u v} (e : q u = q v) : ρ u = ρ v := by
    have ht := h (u * v⁻¹) (by rw [map_mul,map_inv,e,mul_inv_cancel])
    calc
      ρ u = ρ ((u * v⁻¹) * v) := by rw [inv_mul_cancel_right]
      _ = ρ v := by rw [map_mul,ht,one_mul]
  refine ⟨⟨⟨fun j ↦ ρ (s j),?_⟩,?_⟩,fun u ↦ he (hs _)⟩
  · change ρ (s 1) = 1
    exact (he ((hs 1).trans (map_one q).symm)).trans (map_one ρ)
  · intro a b
    change ρ (s (a * b)) = ρ (s a) * ρ (s b)
    rw [← map_mul]
    exact he (by rw [map_mul,hs,hs,hs])

/-- On the direct product, the scalar factor acts by the character of degree a. -/
def product (ρ : Representation ℂ K V) (a : ℕ) : Representation ℂ (K × ℂˣ) V where
  toFun p := ((p.2 : ℂ) ^ a) • ρ p.1
  map_one' := by rw [Prod.fst_one,Prod.snd_one,Units.val_one,one_pow,one_smul,map_one]
  map_mul' p r := by
    simp only [Prod.fst_mul,Prod.snd_mul,Units.val_mul,mul_pow,map_mul]
    apply LinearMap.ext
    intro v
    simp only [Module.End.mul_apply,LinearMap.smul_apply,map_smul,smul_smul]
    rw [mul_comm]

/-- A power matching the character on the common cyclic center gives
an action of the quotient. -/
theorem extend (q : K × ℂˣ →* J) (hq : Function.Surjective q) (z : K) (ζ : ℂ)
    (hker : ∀ (k : K) (t : ℂˣ), q (k,t) = 1 →
      ∃ i : ℕ, k = z ^ i ∧ (t : ℂ) * ζ ^ i = 1)
    (ρ : Representation ℂ K V) (a : ℕ)
    (hz : ∀ (i : ℕ) v, ρ (z ^ i) v = (ζ ^ i) ^ a • v) :
    ∃ σ : Representation ℂ J V, ∀ k t, σ (q (k,t)) = ((t : ℂ) ^ a) • ρ k := by
  suffices h : ∀ p, q p = 1 → product ρ a p = 1 by
    obtain ⟨σ,hσ⟩ := descend q hq (product ρ a) h
    exact ⟨σ,fun k t ↦ hσ (k,t)⟩
  rintro ⟨k,t⟩ ht
  obtain ⟨i,rfl,hi⟩ := hker k t ht
  apply LinearMap.ext
  intro v
  change (t : ℂ) ^ a • ρ (z ^ i) v = v
  rw [hz,smul_smul,← mul_pow,hi,one_pow,one_smul]

end ABPTV.ScalarCircle
end ClassicalFPP
