import SharedGK.Modules.Basic
import AlgebraicFPP.RegularCommutator
import AlgebraicFPP.RegularIdentityOnKernel

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace CompactQuotient

variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ B]
  (r : A →ₐc[ℂ] B) (hi : Function.Injective r)

/-- The kernel of a morphism with injective differential out of a
connected algebraic group is central. A regular function isolating the
identity on the kernel is constant on every commutator with a fixed
element of the kernel. -/
theorem kernel_central (ht : Function.Injective (coordinateTangentMap r))
    (hb : AlgebraicPointsSeparate B) (hc : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (y : (pointPullback (F := ℂ) r).ker) (k : Points B) : y.val * k = k * y.val := by
  obtain ⟨b,hb₁,hb₀⟩ := identity_on_kernel r ht
  obtain ⟨a,ha⟩ := regular_commutator y.val b
  have hy : pointPullback (F := ℂ) r y.val = 1 := y.property
  have he (t : Points B) : t.ofConv a = 0 ∨ t.ofConv a = 1 := by
    rw [ha]
    by_cases h : y.val * t * y.val⁻¹ * t⁻¹ = 1
    · exact Or.inr (h ▸ hb₁)
    · exact Or.inl (hb₀ _ (by simp only [map_mul,map_inv,hy,inv_one,one_mul,mul_one,
        mul_inv_cancel]) h)
  have hi : a * a = a := by
    apply hb
    intro p
    rw [map_mul]
    rcases he (toConv p) with e|e <;> simp only [ofConv_toConv] at e <;> rw [e] <;> simp
  have h₁ : (1 : Points B).ofConv a = 1 := by
    simpa only [ha,mul_one,mul_inv_cancel,inv_one] using
      (ha 1).trans (by simpa using hb₁)
  have h' := (hc a hi).resolve_left (by
    intro h₀
    rw [h₀,map_zero] at h₁
    exact zero_ne_one h₁)
  by_contra hne
  have h₀ := hb₀ (y.val * k * y.val⁻¹ * k⁻¹) (by
    simp only [map_mul,map_inv,hy,inv_one,one_mul,mul_one,mul_inv_cancel]) (by
      intro h
      rw [mul_inv_eq_one,mul_inv_eq_iff_eq_mul] at h
      exact hne h)
  rw [← ha,h',map_one] at h₀
  exact one_ne_zero h₀

end CompactQuotient
end ABPTV
end ClassicalFPP
