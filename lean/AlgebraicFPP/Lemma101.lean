import AlgebraicFPP.Covering

/-! Lemma 10.1 for the algebraic Harish–Chandra modules of ABPTV. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV.Inflation
open SectionTen RationalComodule
set_option maxHeartbeats 1300000

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} (p : Inflation A B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) (hb : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] B))

local notation "R" => ambientPresentation P ha
local notation "S" => ambientPresentation (p.upstairs P) hb
variable (c : CentralQuotient (p.compact ha hb P))

include c in
theorem weaklyGood_iff (X : HC.{0} (ambient P ha)) [Simple X] :
    HasProperWeaklyGood hb (p.inflate R S X) ↔ HasProperWeaklyGood ha X :=
  weaklyGood_cover _ (parabolicCorrespondence c rfl) X _ (p.restrictIso ha hb X)

include c in
/-- Lemma 10.1. The original form is invariant and nondegenerate for
the inflated action. The full first levels coincide on the original space,
and proper weakly good realizations are equivalent. -/
theorem lemma101 (D : CompactWeightData P) (X : HC.{0} (ambient P ha)) [hs : Simple X]
    (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ) (hH : HermitianOn R X H) :
    Simple (p.inflate R S X) ∧ HermitianOn S (p.inflate R S X) H ∧
    firstLevel S (p.weights D) (p.inflate R S X) = firstLevel R D X ∧
    (HasProperWeaklyGood hb (p.inflate R S X) ↔ HasProperWeaklyGood ha X) :=
  ⟨(p.simple R S X).mpr hs, p.jointForm R S X H hH, p.firstLevel_eq R S X D,
    p.weaklyGood_iff ha hb c X⟩

include c in
/-- Descent of Theorem 1.1 through any such finite central covering. -/
theorem firstLevelAssertion (D : CompactWeightData P) (C : PositiveCartan (ℂ ⊗[ℝ] g)) :
    FirstLevelAssertion hb (p.weights D) C → FirstLevelAssertion ha D C :=
  p.descend ha hb (parabolicCorrespondence c rfl) D C

end ClassicalFPP.ABPTV.Inflation
