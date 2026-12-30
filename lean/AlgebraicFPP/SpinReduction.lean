import AlgebraicFPP.HCForms
import AlgebraicFPP.HCFirstLevel
import AlgebraicFPP.HCSectionThree
import AlgebraicFPP.SpinDoubleCover
import AlgebraicFPP.SpinNongenuine

/-! Sections 6 and 7. Theorem 1.1 for a double covering is equivalent
to its assertion for the quotient and its assertion for genuine
modules. The equivalence keeps the given infinitesimal character. -/

noncomputable section
open Langlands.HarishChandra
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 3400

open LieAlgebra
namespace ClassicalFPP.ABPTV
open SectionTen RationalComodule WithConv

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation]

/-- The first-level assertion for modules with a prescribed negative
central sign, in the coordinates of the compact group. -/
def GenuineAssertion (z : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) (D : CompactWeightData P)
    (C : PositiveCartan (ℂ ⊗[ℝ] g)) : Prop :=
  ∀ (X : HC.{0} ρP.pair)
    (H : ABPTV.InvariantHermitianForm ρP X) (Λ : C.DominantRealParameter), (ABPTV.inCoordinates ρP X).IsIrreducible →
    (∀ v, atPoint z (ABPTV.inCoordinates ρP X).coaction v = -v) →
    H.Nondegenerate → HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter →
    ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X → Λ.OutsideFPP →
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X)

namespace Inflation

variable (p : Inflation A B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) (hb : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] B))
  (q : CentralQuotient (p.compact ha hb P))

include q in
theorem reductiveLevis_iff : ReductiveLevis (p.upstairs P) ↔ ReductiveLevis P := by
  constructor
  · intro h U _ _ Q
    let Q' := changeCompactGroup (p.upstairs P) Q rfl
    exact leviReductiveDown q Q Q' rfl (h Q')
  · intro h U _ _ Q'
    let Q := changeCompactGroup P Q' rfl
    exact leviReductiveUp q Q Q' rfl (h Q)

include q in
/-- All nongenuine modules are accounted for by the quotient.
Only the genuine assertion requires the spin analysis. -/
theorem firstLevel_double_cover
    (K : ABPTV.CompactRealization B)
    (z : (ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ) (hz : toConv (z.comp p.pullℂ.toAlgHom) = 1)
    (hk : ∀ k : WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ),
      toConv (k.ofConv.comp p.pullℂ.toAlgHom) = 1 → k = 1 ∨ k = toConv z)
    (D : CompactWeightData P) (C : PositiveCartan (ℂ ⊗[ℝ] g)) :
    FirstLevelAssertion hb (p.weights D) C ↔
      FirstLevelAssertion ha D C ∧
        GenuineAssertion (ρP := ambientPresentation (p.upstairs P) hb) z (p.weights D) C := by
  constructor
  · intro h
    refine ⟨p.firstLevelAssertion ha hb q D C h, ?_⟩
    intro X H Λ hi _
    exact presented_of_firstLevelAssertion hb (p.weights D) C h X H Λ hi
  · rintro ⟨orth,spin⟩
    apply firstLevelAssertion_of_presented hb (p.weights D) C
    intro X H Λ hi hH hχ hn hout
    rcases p.kernel_dichotomy (P := P) ha hb q z hz hk X hi with h|h
    · exact p.nongenuine (P := P) ha hb q K D C orth X H Λ hi h hH hχ hn hout
    exact spin X H Λ hi h hH hχ hn hout

end Inflation
end ClassicalFPP.ABPTV
