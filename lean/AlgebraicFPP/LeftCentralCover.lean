import SharedGK.Modules.Basic
import AlgebraicFPP.Lemma101
import AlgebraicFPP.LeftWeaklyGood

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
/-- Proper weakly good realization by left derived induction in degree
`dim (u ∩ k)` is preserved and reflected by a finite central covering. -/
theorem properLeft_cover_iff (X : HC.{0} (ambient P ha)) [Simple X] :
    HasProperLeftWeaklyGood hb (p.inflate R S X) ↔ HasProperLeftWeaklyGood ha X :=
  (hasProperLeftWeaklyGood_iff hb (p.inflate R S X)).trans
    ((p.weaklyGood_iff ha hb c X).trans (hasProperLeftWeaklyGood_iff ha X).symm)

include c in
/-- Lemma 10.1, with the induction functor of the manuscript.
The identity on vectors preserves both the indicated subspace and its form. -/
theorem lemma101_left (D : CompactWeightData P) (X : HC.{0} (ambient P ha)) [hs : Simple X]
    (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ) (hH : HermitianOn R X H) :
    Simple (p.inflate R S X) ∧ HermitianOn S (p.inflate R S X) H ∧
    firstLevel S (p.weights D) (p.inflate R S X) = firstLevel R D X ∧
    (HasProperLeftWeaklyGood hb (p.inflate R S X) ↔ HasProperLeftWeaklyGood ha X) :=
  ⟨(p.simple R S X).mpr hs, p.jointForm R S X H hH, p.firstLevel_eq R S X D,
    p.properLeft_cover_iff ha hb c X⟩

end ClassicalFPP.ABPTV.Inflation
