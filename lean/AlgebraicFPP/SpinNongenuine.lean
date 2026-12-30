import AlgebraicFPP.CompactFormDescent
import AlgebraicFPP.SpinKernel
import ClassicalFPP.SectionSixSpinConclusion
import AlgebraicFPP.Lemma101

/-! Passage from a representation of the spin group on which the
covering kernel acts trivially to the orthogonal group. The vector
space, the invariant form and the infinitesimal character are fixed. -/

noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 3400

open LieAlgebra
namespace ClassicalFPP.ABPTV.Inflation
open SectionTen RationalComodule WithConv

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} (p : Inflation A B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) (hb : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] B))

local notation "R" => ambientPresentation P ha
local notation "S" => ambientPresentation (p.upstairs P) hb
variable (q : CentralQuotient (p.compact ha hb P))
  (K : ABPTV.CompactRealization B)
  (D : CompactWeightData P) (C : PositiveCartan (ℂ ⊗[ℝ] g))

include q in
theorem quotientCoordinates : SectionSix.QuotientCoordinates p.pullℂ := by
  intro b h
  apply SectionTen.CentralQuotient.functions (r := p.compact ha hb P) q b
  intro x y
  exact h x y.val y.property

include q K in
/-- The nongenuine case of Theorem 1.1. Separation by compact real points
suffices for the form to descend. The central covering lemma applies
to the same simple object and preserves its first noncompact level. -/
theorem nongenuine (orth : FirstLevelAssertion ha D C)
    (X : HC.{0} (ambient (p.upstairs P) hb))
    (H : InvariantHermitianForm S X) (Λ : C.DominantRealParameter)
    (hi : letI : (p.upstairs P).pairCoordinates.Presentation := S
      (inCoordinates S X).IsIrreducible)
    (hk : letI : (p.upstairs P).pairCoordinates.Presentation := S
      ∀ k : WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ),
      toConv (k.ofConv.comp p.pullℂ.toAlgHom) = 1 → ∀ v, atPoint k.ofConv (inCoordinates S X).coaction v = v)
    (hH : H.Nondegenerate) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hno : ¬ HasProperWeaklyGoodRangeRealization S X) (hout : Λ.OutsideFPP) :
    IndefiniteOn H.toForm (firstLevel S (p.weights D) X) := by
  letI : (p.upstairs P).pairCoordinates.Presentation := S
  letI : P.pairCoordinates.Presentation := R
  obtain ⟨Y,rfl⟩ := SectionSix.nongenuine_descends p R S X
    (quotientCoordinates (P := P) p ha hb q) hk
  have hs : Simple Y := (p.simple R S Y).mp ((simple_iff_irreducible S _).mpr hi)
  have hn : ¬ HasProperWeaklyGoodRangeRealization R Y := by
    intro h
    have h₁ := (weaklyGoodRange_iff ha Y).mp h
    have h₂ := (@weaklyGood_iff A B g _ _ _ _ _ _ _ _ _ P p _ _ ha hb q Y hs).mpr h₁
    exact hno ((weaklyGoodRange_iff hb (p.inflate R S Y)).mpr h₂)
  refine SectionSix.indefinite_of_inflated_form p R S D Y H hH
    (p.invariant_form_downstairs K R S Y H) ?_
  intro F hF
  exact presented_of_firstLevelAssertion ha D C orth Y F Λ
    ((simple_iff_irreducible R Y).mp hs) hF hχ hn hout

end ClassicalFPP.ABPTV.Inflation
