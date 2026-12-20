import ClassicalFPP.CompactInjectives
import ClassicalFPP.LieRestrictionInduction

noncomputable section

open CategoryTheory WithConv
open scoped RingTheory.LinearMap

namespace ClassicalFPP

universe u

namespace PairModule

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : AlgebraicPair A g}

/-- At the full compact Lie algebra, normalized averaging makes every pair module projective. -/
theorem projective_of_full_compact_of_integral (h : Function.Surjective P.inclusion)
    (hA : RationalComodule.AlgebraicPointsSeparate A) (l : WithConv (A →ₗ[ℂ] ℂ))
    (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : A) = 1) (T : PairModule.{u} P) :
    Projective T := by
  constructor
  intro X Y f p _
  obtain ⟨s, hs, hps⟩ := CompactHecke.exists_colinear_section X.coaction Y.coaction hA l hl h₁
    (linearMap p) (morphism_intertwines p).2.symm (surjective_of_epi p)
  let s' : Y ⟶ X := ofMap s (intertwines_of_full_compact h s hs)
  have hp : s' ≫ p = 𝟙 Y := hom_ext hps
  exact ⟨f ≫ s', by rw [Category.assoc, hp, Category.comp_id]⟩

end PairModule

namespace RationalInduction

open PairModule TauCeti.Comodule

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (H : LieSubalgebra ℂ g) (P : AlgebraicPair B g) (Q : AlgebraicPair B H)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)

/-- With normalized averaging for the full compact source, enveloping induction
takes every coefficient module to a projective pair module. -/
theorem pairInduced_projective_of_integral (hQ : Function.Surjective Q.inclusion)
    (hB : RationalComodule.AlgebraicPointsSeparate B) (l : WithConv (B →ₗ[ℂ] ℂ))
    (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1) (Z : PairModule.{u} Q) :
    Projective (pairModule H P Q Z hP hi hinc hder) :=
  (lieInductionAdjunction H P Q hP hi hinc hder).map_projective Z
    (projective_of_full_compact_of_integral hQ hB l hl h₁ Z)

end RationalInduction
end ClassicalFPP

