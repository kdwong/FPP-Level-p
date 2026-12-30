import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleWeaklyGood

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

variable {A₀ g₀ L l : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  [Group L] [LieRing l] [LieAlgebra ℂ l] {M : HarishChandraPair L l}
  {P : CartanPair A₀ g₀} (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  {n : ℕ} [NeZero n] (D : DeterminantPair (ambient P ha) M n) (a : ℕ)

/-- Proper weakly good realization in the scalar extension. The
compact Levi is taken with its full scalar torus, and the enlarged
parabolic is the inverse image under the determinant-one projection. -/
def HasProperRealization (Y : GK.{0} M) : Prop :=
  ∃ (B : Type) (hB : CommRing B) (_hHopf : @HopfAlgebra ℂ B _ hB.toSemiring)
    (Q : ProperThetaStableParabolic P B) (hb : IsLinearlyReductive.{0} B)
    (J : Type) (_hJ : Group J) (N : HarishChandraPair J l)
    (E : DeterminantPair (restricted Q hb) N n) (s : N.CompactMap M),
    (∀ k t, s.hom (E.q (k,t)) = D.q ((compactMap Q ha hb).hom k,t)) ∧
    (∀ x, D.p x = E.p x) ∧ (∀ x, D.d x = E.d x) ∧ realized Q hb E s a Y

/-- Exclusion of proper weakly good induction passes to any scalar
extension of the given simple Harish–Chandra module. -/
theorem no_proper (X : HC.{0} (ambient P ha)) (hs : Simple X)
    (hno : ¬ HasProperWeaklyGood ha X) (Y : GK.{0} M)
    (e : X.obj.V ≃ₗ[ℂ] Y.V)
    (he : Extends D.q a X.obj.compactAction Y.compactAction e)
    (hl : ∀ x v, Y.lieAction x (e v) =
      e (X.obj.lieAction (D.p x) v) + ((a : ℂ) * D.d x) • e v) :
    ¬ HasProperRealization ha D a Y := by
  rintro ⟨B,hB,hB',Q,hb,J,hJ,N,E,s,hk,hp,hd,hy⟩
  exact hno ⟨B,hB,hB',Q,hb,weaklyGoodAt Q hb E ha D s hk hp hd a X hs Y
    (D.recover a e he hl) hy⟩

end ABPTV.ScalarCircle
end ClassicalFPP
