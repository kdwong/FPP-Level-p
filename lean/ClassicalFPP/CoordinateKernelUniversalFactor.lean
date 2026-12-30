import SharedGK.Modules.Basic
import ClassicalFPP.RationalComoduleExact

/-! Equality of a coordinate kernel with an ideal from its universal factorization. -/

noncomputable section

namespace ClassicalFPP

universe u

/-- A surjective coordinate presentation has kernel exactly the proposed
ideal when every algebra map annihilating that ideal factors through it. -/
theorem coordinate_kernel_eq_of_factors
    {A B : Type u} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B]
    (r : A →ₐ[ℂ] B) (J : Ideal A)
    (hJ : J ≤ RingHom.ker r.toRingHom)
    (hf : ∀ (S : Type u) [CommRing S] [Algebra ℂ S] (p : A →ₐ[ℂ] S),
      J ≤ RingHom.ker p.toRingHom →
      ∃ e : B →ₐ[ℂ] S, e.comp r = p) :
    RingHom.ker r.toRingHom = J := by
  apply le_antisymm
  · let p := Ideal.Quotient.mkₐ ℂ J
    have hp : J ≤ RingHom.ker p.toRingHom := by
      intro a ha
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
    obtain ⟨e, he⟩ := hf (A ⧸ J) p hp
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hz : r a = 0 := ha
    change p a = 0
    exact (AlgHom.congr_fun he a).symm.trans
      (by change e (r a) = 0; rw [hz, map_zero])
  · exact hJ

end ClassicalFPP
