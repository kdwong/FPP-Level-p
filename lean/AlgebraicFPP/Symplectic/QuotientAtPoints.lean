import ClassicalFPP.SectionTenSubgroup
import ClassicalFPP.RationalPointSeparation

/-! Recognition of a closed subgroup by its complex points. -/
noncomputable section
open Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace ClassicalFPP.SectionTen
open RationalComodule

variable {A B C : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [CommRing C] [HopfAlgebra ℂ C]

/-- Every complex point of the second subgroup lies on the first
subgroup. If complex points separate functions on the second subgroup,
the second quotient factors through the first. -/
theorem quotient_of_points (r : A →ₐc[ℂ] B) (s : A →ₐc[ℂ] C)
    (hr : Function.Surjective r) (hc : AlgebraicPointsSeparate C)
    (h : ∀ p : A →ₐ[ℂ] ℂ, RingHom.ker s.toAlgHom.toRingHom ≤ RingHom.ker p.toRingHom →
      RingHom.ker r.toAlgHom.toRingHom ≤ RingHom.ker p.toRingHom) :
    ∃ b : B →ₐc[ℂ] C, b.comp r = s := by
  apply bialgebra_factor r hr
  intro x hx
  change s x = 0
  apply hc
  intro p
  rw [map_zero]
  refine h (p.comp s.toAlgHom) ?_ hx
  intro y hy
  change s y = 0 at hy
  change p (s y) = 0
  rw [hy,map_zero]

/-- Two quotient Hopf algebras defining the same subgroup on complex
points are canonically isomorphic if points separate their functions. -/
theorem quotient_equiv_of_points (r : A →ₐc[ℂ] B) (s : A →ₐc[ℂ] C)
    (hr : Function.Surjective r) (hs : Function.Surjective s)
    (hb : AlgebraicPointsSeparate B) (hc : AlgebraicPointsSeparate C)
    (h : ∀ p : A →ₐ[ℂ] ℂ, RingHom.ker r.toAlgHom.toRingHom ≤ RingHom.ker p.toRingHom ↔
      RingHom.ker s.toAlgHom.toRingHom ≤ RingHom.ker p.toRingHom) :
    ∃ b : B ≃ₐc[ℂ] C, b.toBialgHom.comp r = s := by
  obtain ⟨b,hb'⟩ := quotient_of_points r s hr hc fun p ↦ (h p).mpr
  obtain ⟨c,hc'⟩ := quotient_of_points s r hs hb fun p ↦ (h p).mp
  have h₁ : c.comp b = BialgHom.id ℂ B := by
    apply DFunLike.ext
    intro y
    obtain ⟨x,rfl⟩ := hr y
    exact (congrArg c (DFunLike.congr_fun hb' x)).trans (DFunLike.congr_fun hc' x)
  have h₂ : b.comp c = BialgHom.id ℂ C := by
    apply DFunLike.ext
    intro y
    obtain ⟨x,rfl⟩ := hs y
    exact (congrArg b (DFunLike.congr_fun hc' x)).trans (DFunLike.congr_fun hb' x)
  exact ⟨BialgEquiv.ofBialgHom b c h₂ h₁,hb'⟩

end ClassicalFPP.SectionTen
