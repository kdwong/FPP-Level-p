import AlgebraicFPP.OrdinaryTangentSum
import ClassicalFPP.UnitaryPairDecomposition

/-! Compact admissibility of every ordinary induction in the SR-V family. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

attribute [local instance] LieRing.ofAssociativeRing

universe u
variable {A₀ B O T g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha} (J : InductionGeometry G O T)

/-- The original discrete coefficient has finite compact multiplicities.
Evaluation on the compact restriction of each test module proves the
same finiteness for the ordinary induction at every split parameter. -/
theorem ordinaryFrom_compactAdmissible
    (Z : Representations.{u} J.leviPair) (hZ : Z.CompactAdmissible)
    (ν : Module.Dual ℂ G.splitSpace) :
    (J.data.ordinaryFrom Z ν).CompactAdmissible := by
  intro V _ _ _ c
  let := c
  let c' : TauCeti.Comodule ℂ O V :=
    TauCeti.Comodule.Corestrict J.data.outer.parabolicData.compact.coordinate.toCoalgHom
  let := c'
  let := Z.coaction
  let := (J.data.ordinaryFrom Z ν).coaction
  obtain ⟨E, _⟩ := J.outer_exists_evaluationEquiv ρX.separates
    J.outerParabolic_sup_compact Z ν c
  have := hZ V c'
  exact Module.Finite.equiv E.symm

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
