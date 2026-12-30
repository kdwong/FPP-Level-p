import SharedGK.Modules.Basic
import AlgebraicFPP.HCObject

/-! The two conjugate summands of a restriction of index two. -/
noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace SectionNine.TwoComponents

variable {K V : Type} [Group K] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ K V) (α : K ≃* K) (d : K →* ℂ)
    (hd : ∀ k, d k = 1 ∨ d k = -1)
    (r : K) (hr : r * r = 1) (hdr : d r = -1) (hα : α r = r)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hB : ∀ k, d k = 1 → ∀ v w, B (ρ (α k) v) (ρ k w) = B v w)

private theorem act_mul (a b : K) (v : V) : ρ (a*b) v = ρ a (ρ b v) := by
  rw [map_mul]
  rfl

include hd hdr hα hB in
/-- A form invariant on the positive component and at a real reflection
is invariant under the full complex compact group with its conjugation. -/
theorem compact_of_reflection (he : ∀ v w, B (ρ r v) (ρ r w) = B v w) :
    ∀ k v w, B (ρ (α k) v) (ρ k w) = B v w := by
  intro k v w
  rcases hd k with h|h
  · exact hB k h v w
  have hk : d (r*k) = 1 := by rw [map_mul,hdr,h]; norm_num
  have ht := hB (r*k) hk v w
  rw [map_mul,hα,act_mul,act_mul,he] at ht
  exact ht

/-- The sum of the given form and its translate by the compact reflection. -/
def reflectedSum : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ := B + (B.comp (ρ r)).compl₂ (ρ r)

theorem reflectedSum_apply (v w : V) :
    reflectedSum ρ r B v w = B v w + B (ρ r v) (ρ r w) := rfl

theorem reflectedSum_symm (h : B.IsSymm) : (reflectedSum ρ r B).IsSymm := by
  constructor
  intro v w
  rw [reflectedSum_apply,reflectedSum_apply,map_add,h.eq,h.eq]

include hd hr hdr hα hB in
/-- The sum is invariant on both components, even though the original
form can have a nontrivial radical on the full space. -/
theorem reflectedSum_compact :
    ∀ k v w, reflectedSum ρ r B (ρ (α k) v) (ρ k w) = reflectedSum ρ r B v w := by
  have hi (v : V) : ρ r (ρ r v) = v := by rw [← act_mul,hr,map_one]; rfl
  refine compact_of_reflection ρ α d hd r hdr hα _ ?_ ?_
  · intro k hk v w
    have he : d (r*k*r) = 1 := by rw [map_mul,map_mul,hdr,hk]; norm_num
    have ht := hB (r*k*r) he (ρ r v) (ρ r w)
    rw [map_mul α,map_mul α,hα,act_mul,act_mul,act_mul,act_mul,hi,hi] at ht
    exact congrArg₂ (· + ·) (hB k hk v w) ht
  · intro v w
    rw [reflectedSum_apply,reflectedSum_apply,hi,hi,add_comm]

end SectionNine.TwoComponents
end ClassicalFPP
