import AlgebraicFPP.ParabolicData

/-! Weakly good realizations at corresponding proper θ-stable parabolics. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV
open SectionTen RationalComodule

section Common
variable {K L K' L' g : Type} [Group K] [Group L] [Group K'] [Group L']
  [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  {H : HarishChandraPair K g} {J : HarishChandraPair L g}
  {H' : HarishChandraPair K' g} {J' : HarishChandraPair L' g}
  {r : J.CompactMap H} {s : J'.CompactMap H'} {p : H'.CompactMap H}
  {q : J'.CompactMap J} {D D' : ParabolicData g}

private theorem comparison_of_eq (e : D = D') (a : D.Stable J) (b : D'.Stable J')
    (w : CoverSquare r s p q) (X : GK.{0} H) [Simple X] (X' : GK.{0} H')
    (i : X' ≅ p.restrict.obj X) :
    ParabolicData.Realizes b s X' ↔ ParabolicData.Realizes a r X := by
  subst D'
  rw [← ParabolicData.realizes_iff a b w X]
  constructor
  · rintro ⟨Y,ξ,hs,hχ,hg,⟨j⟩⟩
    exact ⟨Y,ξ,hs,hχ,hg,⟨i.symm ≪≫ j⟩⟩
  rintro ⟨Y,ξ,hs,hχ,hg,⟨j⟩⟩
  exact ⟨Y,ξ,hs,hχ,hg,⟨i ≪≫ j⟩⟩

end Common

variable {A A' g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing A'] [HopfAlgebra ℝ A']
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {P' : CartanPair A' g}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A')]
  {ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)} {ha' : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A')}
  (p : (ambient P' ha').CompactMap (ambient P ha))

section Fixed
variable {B B' : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing B'] [HopfAlgebra ℂ B']
  (Q : ProperThetaStableParabolic P B) (Q' : ProperThetaStableParabolic P' B')
  (hb : IsLinearlyReductive.{0} B) (hb' : IsLinearlyReductive.{0} B')

/-- Equality of the Lie data and the finite central quotient diagram on the compact groups. -/
def Correspond (p : (ambient P' ha').CompactMap (ambient P ha))
    (Q : ProperThetaStableParabolic P B) (Q' : ProperThetaStableParabolic P' B')
    (hb : IsLinearlyReductive.{0} B) (hb' : IsLinearlyReductive.{0} B') : Prop :=
  parabolicData Q = parabolicData Q' ∧
    ∃ q, CoverSquare (compactMap Q ha hb) (compactMap Q' ha' hb') p q

theorem weaklyGoodAt_cover (c : Correspond p Q Q' hb hb')
    (X : HC.{0} (ambient P ha)) [Simple X] (X' : HC.{0} (ambient P' ha'))
    (i : X'.obj ≅ p.restrict.obj X.obj) :
    WeaklyGoodAt ha' X' Q' hb' ↔ WeaklyGoodAt ha X Q hb := by
  obtain ⟨e,q,w⟩ := c
  have := (HC.simple_iff X).mp (inferInstance : Simple X)
  exact comparison_of_eq e (stableData Q hb) (stableData Q' hb') w X.obj X'.obj i

end Fixed

/-- The correspondence of proper parabolics and of their compact stabilizers. -/
structure ParabolicCorrespondence (p : (ambient P' ha').CompactMap (ambient P ha)) : Prop where
  lift {B : Type} [CommRing B] [HopfAlgebra ℂ B] (Q : ProperThetaStableParabolic P B)
    (hb : IsLinearlyReductive.{0} B) :
    ∃ (B' : Type) (_ : CommRing B') (_ : HopfAlgebra ℂ B')
      (Q' : ProperThetaStableParabolic P' B') (hb' : IsLinearlyReductive.{0} B'),
      Correspond p Q Q' hb hb'
  descend {B' : Type} [CommRing B'] [HopfAlgebra ℂ B'] (Q' : ProperThetaStableParabolic P' B')
    (hb' : IsLinearlyReductive.{0} B') :
    ∃ (B : Type) (_ : CommRing B) (_ : HopfAlgebra ℂ B)
      (Q : ProperThetaStableParabolic P B) (hb : IsLinearlyReductive.{0} B),
      Correspond p Q Q' hb hb'

theorem weaklyGood_cover (c : ParabolicCorrespondence p)
    (X : HC.{0} (ambient P ha)) [Simple X] (X' : HC.{0} (ambient P' ha'))
    (i : X'.obj ≅ p.restrict.obj X.obj) :
    HasProperWeaklyGood ha' X' ↔ HasProperWeaklyGood ha X := by
  constructor
  · rintro ⟨B',_,_,Q',hb',h⟩
    obtain ⟨B,_,_,Q,hb,hc⟩ := c.descend Q' hb'
    exact ⟨B,_,_,Q,hb,(weaklyGoodAt_cover p Q Q' hb hb' hc X X' i).mp h⟩
  rintro ⟨B,_,_,Q,hb,h⟩
  obtain ⟨B',_,_,Q',hb',hc⟩ := c.lift Q hb
  exact ⟨B',_,_,Q',hb',(weaklyGoodAt_cover p Q Q' hb hb' hc X X' i).mpr h⟩

end ClassicalFPP.ABPTV
