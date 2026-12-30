import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleSubalgebra
import AlgebraicFPP.ScalarCircleInfinitesimalRestriction
import AlgebraicFPP.WeaklyGood
import ClassicalFPP.LeviOppositeCartanProjection
import ClassicalFPP.CentralShiftPolynomial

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

/-- The infinitesimal character on the enlarged Levi, written on the
original Cartan and on the additional scalar direction. -/
def extendedCharacter (a : ℕ) (ξ : Module.Dual ℂ Q.C.h) :
    Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (E.enlarged Q.l)) →ₐ[ℂ] ℂ :=
  ((cartanEnvelopingEvaluation (ξ + Q.rhoL)).comp Q.leviOppositeCartanProjection).comp
    (centerProjection (E.projectLie Q.l) (E.projectScalar Q.l) a
      (E.subSplitting (leviStable Q hb)).onto)

/-- With the opposite PBW convention, the normalized parameter of the
determinant-one Levi is the original Cartan coordinate. -/
theorem parameter_restriction (a : ℕ) (ξ : Module.Dual ℂ Q.C.h)
    (Z : GK.{0} (E.stable (leviStable Q hb)).pair)
    (hZ : HasInfinitesimalCharacter Z.lieAction (extendedCharacter Q hb E a ξ))
    (W : GK.{0} (levi Q hb))
    (hw : W = (E.restrict (leviStable Q hb)).inclusion.restrict.obj Z) :
    letI := restrictedPresentation Q hb
    Q.HasLeviInfinitesimalCharacter W ξ := by
  letI := restrictedPresentation Q hb
  subst W
  refine ⟨Q.leviOppositeCartanProjection,Q.leviOppositeCartanProjection_congruence,?_⟩
  exact (E.subSplitting (leviStable Q hb)).restrict_infinitesimal Z.lieAction a
    ((cartanEnvelopingEvaluation (ξ + Q.rhoL)).comp Q.leviOppositeCartanProjection) hZ

end ABPTV.ScalarCircle
end ClassicalFPP
