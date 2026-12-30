import SharedGK.Modules.Basic
import AlgebraicFPP.RealSubgroupClosure

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A

open ABPTV
variable (K : CompactRealization A) (S : Subgroup (WithConv (A →ₐ[ℝ] ℝ)))

include K in
/-- Suppose that a regular map of the compact group retracts its real points
to the kernel of a character and fixes the equation of the kernel over
every complex algebra. Then the real closure has exactly the principal
defining ideal of the kernel. A connected group has connected kernel
under this additional retraction hypothesis. -/
theorem character_retraction (u : B) (f : (B) →ₐ[ℂ] (B))
    (hu : ∀ s : S, complexPoint A s.val.ofConv u = 1)
    (hr : ∀ k : K.K, ∃ s : S, ∀ x, (K.complexPoints k).ofConv (f x) =
      complexPoint A s.val.ofConv x)
    (he : ∀ {C : Type} [CommRing C] [Algebra ℂ C] (v : (B) →ₐ[ℂ] C),
      v u = 1 → ∀ x, v (f x) = v x)
    (hc : ∀ x : B, x * x = x → x = 0 ∨ x = 1) :
    restriction S u = 1 ∧
    (∀ x, restriction S x = 0 → ∃ a, x = (u - 1) * a) ∧
    (∀ e : ℂ ⊗[ℝ] realCoordinate S, e * e = e → e = 0 ∨ e = 1) := by
  have hv : restriction S u = 1 := by
    apply separating S
    intro s
    rw [complex_restrict,hu,map_one]
  have hk (x : B) (hx : restriction S x = 0) : f x = 0 := by
    apply K.separating
    intro k
    obtain ⟨s, hs⟩ := hr k
    exact (hs x).trans (((restriction_eq_zero S x).mp hx s).trans (map_zero _).symm)
  refine ⟨hv,?_,?_⟩
  · intro x hx
    let I := Ideal.span ({u - 1} : Set (B))
    let q := Ideal.Quotient.mkₐ ℂ I
    have hq : q u = 1 := by
      rw [← sub_eq_zero,← map_one q,← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have hxq : q x = 0 := by
      rw [← he (C := (B) ⧸ I) q hq x,hk x hx]
      exact map_zero q
    have hxI : x ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hxq
    exact Ideal.mem_span_singleton.mp hxI
  intro t
  obtain ⟨e,rfl⟩ := surjective S t
  intro hee
  have hfe : f e * f e = f e := by
    apply sub_eq_zero.mp
    rw [← map_mul,← map_sub]
    apply hk
    rw [map_sub,map_mul,hee,sub_self]
  have hr' : restriction S (f e) = restriction S e := he (restriction S).toAlgHom hv e
  rw [← hr']
  rcases hc _ hfe with h|h
  · exact Or.inl (by rw [h,map_zero])
  · exact Or.inr (by rw [h,map_one])

end ClassicalFPP.CompactFactor
