import SharedGK.Modules.Basic
import AlgebraicFPP.SelectedIntermediate

noncomputable section
open Langlands.HarishChandra

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP
namespace BottomLayerCartan

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀

open SectionFour

open ABPTV


attribute [local instance 100] LieRing.ofAssociativeRing

/-- The intermediate inducing datum retains the fine parameter of the
original compact type under the two relative inductions. -/
theorem selected_between_with_parameter
    {X : HC.{0} ρP.pair} (I : ABPTV.BottomLayerInput C X)
    (Z : ABPTV.CorrespondingLeviDatum C X I.weight I.lambdaA)
    (h23 : ABPTV.Theorem23Statement P)
    (b : C.Weight) (hb : C.Dominant (fun _ ↦ True) b) (hne : b ≠ 0)
    (hc : (C.atWeight b hb hne).ContainsLambdaAParabolic I.lambdaA)
    (W : ABPTV.CorrespondingLeviDatum (C.atWeight b hb hne) X I.weight I.lambdaA)
    (H : Q.C.h) (hr : ∃ Y : P.kReal, (H : 𝔤) = Complex.I ⊗ₜ[ℝ] (Y : g₀))
    (hre : ∀ α : Q.C.h.root, (α.val H).im = 0)
    (hl : ∀ α : Q.C.h.root, 0 ≤ (α.val Q.grading).re → 0 ≤ (α.val H).re)
    (hu : ∀ α : Q.C.h.root, 0 ≤ (α.val H).re →
      0 ≤ (α.val (C.includeCompact (C.projectedParameterCompactGrading b))).re)
    (hp : nonnegativeRootSubalgebra Q.C.h H ≠ ⊤) :
    ∃ (a : C.Weight) (ha : C.Dominant (fun _ ↦ True) a) (hn : a ≠ 0),
      let U := C.projectedParameterParabolic a ha hn
      let R := C.projectedParameterParabolic b hb hne
      let T := C.atWeight a ha hn
      let V := C.atWeight b hb hne
      ∃ (Y : CorrespondingLeviDatum T X I.weight I.lambdaA)
        (N : NestedNormalizedParabolicData Q U) (M : NestedNormalizedParabolicData U R),
        C.includeCompact T.compactGrading = H ∧
        Y.parameter + U.rhoU = C.fineParameter I h23 ∧
        RelativePacketSubquotient N T (I.lambdaA - U.rhoU.comp T.includeCompact)
          Z.inducing Y.inducing ∧
        RelativePacketSubquotient M V (I.lambdaA - R.rhoU.comp V.includeCompact)
          Y.inducing W.inducing := by
  obtain ⟨a,ha,hn,ht,N,M,hg,hN,hM⟩ := C.selected_between I Z h23 b hb hne hc W H hr hre hl hu hp
  let T := C.atWeight a ha hn
  let J := C.onGrading a ha hn I ht
  let Y := T.selectedAtFineParameter J h23
  exact ⟨a,ha,hn,Y,N,M,hg,
    (T.selected_parameter_shift J h23).trans (C.fineParameter_onGrading I h23 a ha hn ht),hN,hM⟩

end BottomLayerCartan
end ClassicalFPP
