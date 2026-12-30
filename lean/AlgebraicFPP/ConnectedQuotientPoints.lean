import SharedGK.Modules.Basic
import SharedGK.RationalRepresentations.Points
import ClassicalFPP.SectionTenIntegral
import ClassicalFPP.FiniteCoefficientHopf
import AlgebraicFPP.PrincipalOpenImage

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

open SectionTen
variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ B]
  (r : A →ₐc[ℂ] B) (hi : Function.Injective r)

include hi in
/-- Injectivity on regular functions implies surjectivity on complex
points for a morphism from a connected affine algebraic group. -/
theorem points_surjective (hb : AlgebraicPointsSeparate B)
    (hc : ∀ e : B, e * e = e → e = 0 ∨ e = 1) :
    Function.Surjective (pointPullback (F := ℂ) r) := by
  letI := isDomain_of_connected_algebraicPointsSeparate hb hc
  have sep : AlgebraicPointsSeparate A := by
    intro a b he
    exact hi (hb _ _ fun p ↦ he (p.comp r.toAlgHom))
  obtain ⟨a,ha,h⟩ := principal_open_image r.toAlgHom hi
  have hu (y : Points A) (hy : y.ofConv a ≠ 0) :
      ∃ p : Points B, pointPullback r p = y := by
    obtain ⟨p,hp⟩ := h y.ofConv hy
    exact ⟨toConv p,WithConv.ext hp⟩
  intro x
  have hne : leftTranslate x a ≠ 0 := by
    intro he
    apply ha
    apply sep
    intro p
    have h₀ := leftTranslate_eval x (x⁻¹ * toConv p) a
    rw [he,map_zero,mul_inv_cancel_left] at h₀
    exact h₀.symm.trans (map_zero p).symm
  have hprod : r (a * leftTranslate x a) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (fun e ↦ ha (hi (e.trans (map_zero r).symm)))
      (fun e ↦ hne (hi (e.trans (map_zero r).symm)))
  obtain ⟨q,hq⟩ : ∃ q : A →ₐ[ℂ] ℂ, q (a * leftTranslate x a) ≠ 0 := by
    by_contra! hn
    have e := sep _ _ fun q ↦ (hn q).trans (map_zero q).symm
    exact hprod ((congrArg r e).trans (map_zero r))
  rw [map_mul] at hq
  obtain ⟨u,hu'⟩ := hu (toConv q) (left_ne_zero_of_mul hq)
  obtain ⟨v,hv⟩ := hu (x * toConv q) (by
    rw [← leftTranslate_eval]
    exact right_ne_zero_of_mul hq)
  exact ⟨v * u⁻¹,by rw [map_mul,map_inv,hv,hu',mul_inv_cancel_right]⟩

end CompactQuotient
end ABPTV
end ClassicalFPP
