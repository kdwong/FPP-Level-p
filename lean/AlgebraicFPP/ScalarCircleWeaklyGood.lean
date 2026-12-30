import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleLeviParameter
import AlgebraicFPP.ScalarCircleRealization
import SharedGK.ParabolicPairs.RightInduction

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
namespace ABPTV.ScalarCircle
variable {A₀ B g₀ J l : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  [CommRing B] [HopfAlgebra ℂ B] [Group J] [LieRing l] [LieAlgebra ℂ l]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hb : IsLinearlyReductive.{0} B) {n : ℕ} [NeZero n]
  {N : HarishChandraPair J l}
  (E : DeterminantPair (restricted Q hb) N n)

variable {L : Type} [Group L] {M : HarishChandraPair L l}
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (D : DeterminantPair (ambient P ha) M n)
  (s : N.CompactMap M)

/-- Realization by induction from the inverse image of a proper parabolic.
The scalar character has zero pairing with every coroot. The shift is
therefore measured on the same Cartan, with the weak inequalities. -/
def realized (a : ℕ) (Y : GK.{0} M) : Prop :=
  ∃ (Z : HC.{0} (E.stable (leviStable Q hb)).pair) (ξ : Module.Dual ℂ Q.C.h),
    Simple Z ∧ HasInfinitesimalCharacter Z.obj.lieAction (extendedCharacter Q hb E a ξ) ∧
    (∀ β, 0 ≤ Q.shiftedPairing ξ β) ∧
    Nonempty (Y ≅ (s.rightCohomologicalInduction (E.projection (positiveProjection Q hb))
      Q.degree).obj Z.obj)

/-- Descent of a proper weakly good realization, including equality on
any number of radical walls. -/
theorem weaklyGoodAt
    (he : ∀ k t, s.hom (E.q (k,t)) = D.q ((compactMap Q ha hb).hom k,t))
    (hp : ∀ x, D.p x = E.p x) (hd : ∀ x, D.d x = E.d x)
    (a : ℕ) (X : HC.{0} (ambient P ha)) (hX : Simple X) (Y : GK.{0} M)
    (e : X.obj ≅ (D.down a).obj Y) (hy : realized Q hb E s a Y) :
    WeaklyGoodAt ha X Q hb := by
  obtain ⟨Z,ξ,hZ,hχ,hpos,⟨j⟩⟩ := hy
  have := (HC.simple_iff X).mp hX
  obtain ⟨W,hW,hw,i⟩ := E.descend (positiveProjection Q hb) D (compactMap Q ha hb)
    s he hp hd a Q.degree X.obj Z hZ (e ≪≫ (D.down a).mapIso j)
  exact ⟨W,ξ,hW,parameter_restriction Q hb E a ξ Z.obj hχ W.obj hw,hpos,i⟩

end ABPTV.ScalarCircle
end ClassicalFPP
