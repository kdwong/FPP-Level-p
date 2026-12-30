import SharedGK.Modules.Basic
import ClassicalFPP.OrdinaryInductionGeometry

/-! The normalized inner inducing differential on the common Cartan. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

open SectionFour
attribute [local instance] LieRing.ofAssociativeRing

universe u

variable {A B O T g₀ : Type u}
  [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [CommRing O] [HopfAlgebra ℂ O] [CommRing T] [HopfAlgebra ℂ T]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} {C : BottomLayerCartan D Q}
  {alpha : Module.Dual ℂ D.h} {G : CartanGeometry Q D C alpha}
  (J : InductionGeometry G O T)

private theorem three_scalars {V : Type u} [AddCommGroup V] [Module ℂ V]
    (x y z : V) (a b c : ℂ) (h : y = a • x) (e : z = y + c • x) :
    z + b • x = (a + b + c) • x := by
  rw [e, h, ← add_smul, ← add_smul, add_right_comm a c b]

/-- The normalized inner inducing action is scalar on the whole
inner parabolic. Its three terms are the fine differential pulled back
through the Levi retraction, the continuous twist and the half-density. -/
theorem innerFineCoefficient_action
    (gamma : Representations.{u} J.cartanPair) (hgamma : IsFineAt gamma (G.lambda - G.rhoU))
    (nu : Module.Dual ℂ G.splitSpace) (X : J.data.inner.parabolicData.parabolic) (v : gamma.V) :
    let N := J.data.inner
    let W := pairCharacterTwist (J.data.innerSplit.character nu) (N.inflationFunctor.obj gamma)
    W.action X v =
      ((G.lambda - G.rhoU) (N.parabolicData.projection X) +
        (J.data.innerSplit.character nu).differential X + N.halfDensity.differential X) • v := by
  let N := J.data.inner
  let rho := J.data.innerSplit.character nu
  let M := (Representations.restrictLieFunctor N.parabolicData.projection
    N.parabolicData.projection_inclusion N.parabolicData.projection_adjoint).obj gamma
  have hinflate : (N.inflationFunctor.obj gamma).action X v =
      gamma.action (N.parabolicData.projection X) v + N.halfDensity.differential X • v :=
    pairCharacterTwist_action N.halfDensity M X v
  exact (pairCharacterTwist_action rho (N.inflationFunctor.obj gamma) X v).trans
    (three_scalars (V := gamma.V) v _ _ _ (rho.differential X)
      (N.halfDensity.differential X) (hgamma.2.2 (N.parabolicData.projection X) v) hinflate)

/-- On the common Cartan the fine coefficient contributes
$\lambda_a-\rho(\mathfrak u)$, the inner twist contributes the same
split differential as in the outer induction, and normalized induction
adds the inner half-density. -/
theorem innerFineCoefficient_action_cartan
    (gamma : Representations.{u} J.cartanPair) (hgamma : IsFineAt gamma (G.lambda - G.rhoU))
    (nu : Module.Dual ℂ G.splitSpace) (H : G.cartan) (v : gamma.V) :
    let N := J.data.inner
    let W := pairCharacterTwist (J.data.innerSplit.character nu) (N.inflationFunctor.obj gamma)
    W.action (J.innerCartanLift H) v =
      ((G.lambda - G.rhoU) H + nu (J.splitProjection H.val) +
        N.halfDensity.differential (J.innerCartanLift H)) • v := by
  dsimp only
  rw [J.innerFineCoefficient_action gamma hgamma nu (J.innerCartanLift H) v,
    J.innerCartanLift_retraction, J.data.innerSplit.differential, J.inner_split,
    J.innerCartanLift_include]

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
