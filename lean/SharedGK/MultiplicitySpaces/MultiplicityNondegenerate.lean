import SharedGK.MultiplicitySpaces.MultiplicitySpaces
import SharedGK.Subquotients.Multiplicities

/-! Nondegeneracy of Hermitian forms on the spaces of copies of a compact type. -/

noncomputable section
open TauCeti.Comodule ClassicalFPP.RationalComodule
open Langlands.HarishChandra Langlands.RealCoveringGroups
open Representation.IntertwiningMap (toLinearMapl)

namespace ClassicalFPP.ABPTV

set_option autoImplicit false

variable {A U W M : Type} [CommRing A] [HopfAlgebra ℂ A]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup M] [Module ℂ M]

/-- Suppose that the ambient invariant Hermitian form is nondegenerate.
For every choice of a multiplicity factor on a simple type, the factor is
nondegenerate. Indeed a nonzero adjoint onto the type has a rational section,
which pairs nontrivially with the given copy. -/
theorem IsMultiplicityForm.nondegenerate_of_compact
    {E : M →ₗ[ℂ] U →ₗ[ℂ] W} {b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} {m : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ}
    (hm : IsMultiplicityForm E b m)
    (γ : CoordinateConjugation A) (hA : AlgebraicPointsSeparate A) (hr : IsLinearlyReductive.{0} A)
    (a : TauCeti.Comodule ℂ A U) (d : TauCeti.Comodule ℂ A W)
    (e : linearIntertwiners a d ≃ₗ[ℂ] M) (he : ∀ f, E (e f) = typeEvaluation a d f)
    (hs : letI := a; Nontrivial U ∧ ∀ S : TauCeti.Subcomodule ℂ A U, S = ⊥ ∨ S = ⊤)
    (p : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hpos : ∀ u, u ≠ 0 → 0 < (p u u).re)
    (hi : ∀ (s : WithConv (A →ₐ[ℂ] ℂ)) x y,
      p (atPoint (γ.point s).ofConv a x) (atPoint s.ofConv a y) = p x y)
    (hb : ∀ (s : WithConv (A →ₐ[ℂ] ℂ)) x y,
      b (atPoint (γ.point s).ofConv d x) (atPoint s.ofConv d y) = b x y)
    (hsym : b.IsSymm) (hnd : b.SeparatingLeft) : m.Nondegenerate := by
  letI := a
  letI := d
  letI : Nontrivial U := hs.1
  have hms := hm.isSymm hsym
  obtain ⟨q, _, hq⟩ := hm
  have hp := (nondegenerate_of_diagonal_positive p hpos).2
  have hleft : m.SeparatingLeft := by
    intro r
    obtain ⟨f, rfl⟩ := e.surjective r
    intro hf
    obtain ⟨l, hl⟩ := exists_finiteHermitianAdjoint p hp b (typeEvaluation a d f)
    let t : Hom ℂ A W U := ⟨l, hermitianAdjoint_colinear γ hA a d p hp b hi hb f l hl⟩
    have ht : t = 0 := by
      by_contra hn
      have htop : t.range = ⊤ := by
        rcases hs.2 t.range with h | h
        · exfalso
          apply hn
          apply Hom.ext
          intro w
          have hw : t w ∈ t.range := Hom.mem_range.mpr ⟨w, rfl⟩
          rw [h] at hw
          exact TauCeti.Subcomodule.mem_bot.mp hw
        · exact h
      have surj : Function.Surjective t := by
        intro u
        apply Hom.mem_range.mp
        rw [htop]
        exact TauCeti.Subcomodule.mem_top u
      obtain ⟨g, hg⟩ := postcompose_surjective hr t surj (Hom.id ℂ A U)
      obtain ⟨u, hu⟩ := exists_ne (0 : U)
      have hiu : l (g u) = u := DFunLike.congr_fun hg u
      have hv := hq (e f) (e g) u u
      rw [he, he, hf, zero_mul] at hv
      have hpu : p u u = 0 := by
        have h := hl u (g u)
        rw [hiu] at h
        exact h.trans hv
      have hpu' := hpos u hu
      rw [hpu, Complex.zero_re] at hpu'
      exact lt_irrefl _ hpu'
    have hf₀ : f = 0 := by
      apply Hom.ext
      intro u
      apply hnd
      intro v
      have h := hl u v
      have hv : l v = 0 := DFunLike.congr_fun ht v
      rw [hv, map_zero] at h
      exact h.symm
    rw [hf₀, map_zero]
  exact ⟨hleft, fun f hf ↦ hleft f (fun g ↦ hms.eq_iff.mp (hf g))⟩

end ClassicalFPP.ABPTV
