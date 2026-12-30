import AlgebraicFPP.OppositeEvaluationCriterion
import AlgebraicFPP.OrdinaryInducingForms
import AlgebraicFPP.OppositeLineTransfer
import AlgebraicFPP.OrdinaryOppositeParameters
import AlgebraicFPP.OrdinaryTemperedForm
import AlgebraicFPP.MixedSubquotients
import AlgebraicFPP.OrdinaryAdmissible

/-! The compact real form on selected constituents at real split parameters. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

attribute [local instance] LieRing.ofAssociativeRing

open Langlands.HarishChandra ClassicalFPP.ABPTV ClassicalFPP.RationalComodule ClassicalFPP.SectionSeven
set_option maxRecDepth 5000
variable {A₀ B O T g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha} (J : InductionGeometry G O T)

variable (Z : Representations.{0} J.leviPair) (ν : Module.Dual ℂ G.splitSpace)
  (K : CompactRealization A₀) (X : HC.{0} ρX.pair)

local notation "U" => J.data.ordinaryFrom Z (-ν)
local notation "S" => J.data.ordinaryFrom Z ν
local notation "V" => ABPTV.inCoordinates (P := P.pairCoordinates) ρX X
local notation "θK" => cartanEquivariant_of_connected (P := P) C.ambientConnected

include K in
/-- Let a type of inducing multiplicity one occur in a simple
constituent at a real split parameter. A positive inducing form and
regular comparison on a complex line give an invariant pairing for
the compact real form on that constituent. No regularity is assumed
at the given parameter. -/
theorem compactRealFormPairing_of_regular_line (hs : Simple X)
    (hZ : Z.IsHarishChandra) (hx : Representations.IsSubquotient (V) (S))
    (δ : CompactType A₀) (ho : δ.Occurs (V).coaction)
    (hm : CartanPair.InducingMultiplicityOne J.leviPair
      J.data.outer.parabolicData.compact.coordinate Z δ.action)
    (hν : ∀ (H : G.splitSpace) (Y : g₀), H.val.val = (1 : ℂ) ⊗ₜ[ℝ] Y → (ν H).im = 0)
    (hp : J.HasPositiveInducingForm Z) (hline : J.HasRegularOppositeLine Z ν) :
    HasCompactRealFormPairing (P := P) X := by
  have ha : Z.CompactAdmissible := by
    intro W _ _ _ c
    exact Z.finite_compactHom hZ W c
  obtain ⟨b, hskew, hbs, hpos⟩ := hp
  have h₀ := J.hasPositiveEvaluationForm_of_levi Z b hskew K hbs hpos
  exact J.data.outer.compactRealFormPairing_of_opposite_evaluation Z K J.data.outerSplit ν
    C.realAdjoint (θK) J.outerParabolic_sup_compact J.outer_tangent_intersection X hs ha hx δ ho hm
    (J.hasOppositeEvaluationPairing Z ν K hν h₀) hline

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
