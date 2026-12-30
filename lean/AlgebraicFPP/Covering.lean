import AlgebraicFPP.LeviMean
import AlgebraicFPP.CoverInflation

/-! The correspondence of all proper weakly good realizations in Lemma 10.1. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV
open SectionTen RationalComodule WithConv
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {A A' B B' g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing A'] [HopfAlgebra ℝ A']
  [CommRing B] [HopfAlgebra ℂ B] [CommRing B'] [HopfAlgebra ℂ B']
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {P' : CartanPair A' g}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A')]
  {ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)} {ha' : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A')}
  {p : (ambient P' ha').CompactMap (ambient P ha)} (c : CentralQuotient p)
  (Q : ProperThetaStableParabolic P B) (Q' : ProperThetaStableParabolic P' B')
  (e : (Q.grading : ℂ ⊗[ℝ] g) = (Q'.grading : ℂ ⊗[ℝ] g))

local notation "r" => pointPullback Q.restriction (F := ℂ)
local notation "s" => pointPullback Q'.restriction (F := ℂ)

include c e in
theorem leviCover (hb : IsLinearlyReductive.{0} B) (hb' : IsLinearlyReductive.{0} B') :
    ∃ q, CoverSquare (compactMap Q ha hb) (compactMap Q' ha' hb') p q := by
  have h := leviStabilizer Q ha hb
  rw [e] at h
  exact h.cover (leviStabilizer Q' ha' hb') c

include c in
/-- A central covering with the same Cartan involution gives the required
correspondence for all proper parabolics. -/
theorem parabolicCorrespondence (hθ : P'.theta = P.theta) :
    ParabolicCorrespondence p where
  lift := by
    intro D _ _ R hR
    let S := changeCompactGroup P' R hθ
    have hS := leviReductiveUp c R S rfl hR
    exact ⟨_,_,_,S,hS,(parabolicData_changeCompactGroup P' R hθ).symm,
      leviCover c R S rfl hR hS⟩
  descend := by
    intro D _ _ S hS
    let R := changeCompactGroup P S hθ.symm
    have hR := leviReductiveDown c R S rfl hS
    exact ⟨_,_,_,R,hR,parabolicData_changeCompactGroup P S hθ.symm,
      leviCover c R S rfl hR hS⟩

end ClassicalFPP.ABPTV
