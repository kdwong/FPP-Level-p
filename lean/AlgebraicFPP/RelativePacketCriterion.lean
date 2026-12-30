import ClassicalFPP.SectionFourProposition45Auxiliary
import AlgebraicFPP.RelativeProjectedSelection
import AlgebraicFPP.SelectedParameterEvaluation
import SharedGK.Modules.Basic

/-! A criterion for a property of a coarsening of the projected parabolic. -/
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 610000
set_option cleanup.letToHave false
set_option Elab.async false
set_option maxRecDepth 3400

namespace ClassicalFPP.BottomLayerCartan

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)


open SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

/-- For an arbitrary grading, it suffices to prove the assertion for a relative
packet with the prescribed restriction to the compact Cartan. -/
theorem of_refined_packet
    {X : HC.{0} ρP.pair} (I : ABPTV.BottomLayerInput C X)
    (h23 : ABPTV.Theorem23Statement P)
    (E : C.Weight → Prop) (G F : D.h → Prop)
    (T : ∀ (A : Type) [CommRing A] [HopfAlgebra ℂ A]
      (U : ProperThetaStableParabolic P A) [U.ambientPair.Presentation]
      (V : BottomLayerCartan D U), ABPTV.BottomLayerInput V X → Prop)
    (w : C.Weight) (hw : C.Dominant (fun _ ↦ True) w) (hn : w ≠ 0)
    (hc : (C.atWeight w hw hn).ContainsLambdaAParabolic I.lambdaA)
    (he : E I.weight) (hg : G (C.atWeight w hw hn).compactGrading)
    (chosen :
      ∃ (y : C.Weight) (hy : C.Dominant (fun _ ↦ True) y) (hny : y ≠ 0),
        let V := C.atWeight w hw hn
        let V' := C.atWeight y hy hny
        ∃ (ht : V'.ContainsLambdaAParabolic I.lambdaA)
          (M : NestedNormalizedParabolicData (C.projectedParameterParabolic y hy hny)
            (C.projectedParameterParabolic w hw hn)),
          let W := (C.onGrading w hw hn I hc).selectedLevi h23
          let Y := V'.selectedAtFineParameter (C.onGrading y hy hny I ht) h23
          F V'.compactGrading ∧
          RelativePacketSubquotient M V
            (I.lambdaA - (C.projectedParameterParabolic w hw hn).rhoU.comp V.includeCompact)
            Y.inducing W.inducing)
    (step : ∀ (A : Type) [CommRing A] [HopfAlgebra ℂ A]
      (U : ProperThetaStableParabolic P A) [U.ambientPair.Presentation]
      (V : BottomLayerCartan D U) (L : ABPTV.BottomLayerInput V X),
      E L.weight → G V.compactGrading →
      ∀ (A' : Type) [CommRing A'] [HopfAlgebra ℂ A']
        (U' : ProperThetaStableParabolic P A') [U'.ambientPair.Presentation]
        (V' : BottomLayerCartan D U') (M : NestedNormalizedParabolicData U' U)
        (μ a : V'.Weight), μ = L.weight → a = L.lambdaA →
        ∀ (Z : ABPTV.CorrespondingLeviDatum V' X μ a),
        F V'.compactGrading →
        (∀ H, (Z.parameter + U'.rhoU) (V'.includeCompact H) =
          V.fineParameter L h23 (V.includeCompact H)) →
        ∀ ν : V.Weight,
          RelativePacketSubquotient M V ν Z.inducing (L.selectedLevi h23).inducing →
          T A U V L) :
    T _ (C.projectedParameterParabolic w hw hn) (C.atWeight w hw hn)
      (C.onGrading w hw hn I hc) := by
  refine chosen.elim fun y ey ↦ ey.elim fun hy eny ↦ eny.elim fun hny ed ↦ ?_
  refine Exists.elim ed fun ht eM ↦ eM.elim fun M hM ↦ ?_
  proof_checkpoint "packet: pair"
  let V := C.atWeight w hw hn
  let V' := C.atWeight y hy hny
  let L := C.onGrading w hw hn I hc
  let L' := C.onGrading y hy hny I ht
  checked_auxiliary =>
    exact step _ (C.projectedParameterParabolic w hw hn) V L he hg
      _ (C.projectedParameterParabolic y hy hny) V' M L'.weight L'.lambdaA
      (Eq.refl I.weight) (Eq.refl I.lambdaA) (V'.selectedAtFineParameter L' h23) hM.1
      (C.selected_at_two_gradings I h23 w hw hn hc y hy hny ht)
      (I.lambdaA - (C.projectedParameterParabolic w hw hn).rhoU.comp V.includeCompact) hM.2

end ClassicalFPP.BottomLayerCartan
