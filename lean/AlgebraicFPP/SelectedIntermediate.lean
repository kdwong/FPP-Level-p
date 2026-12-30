import SharedGK.Modules.Basic
import AlgebraicFPP.ProjectedNesting
import AlgebraicFPP.Symplectic.NestedAtGrading
import AlgebraicFPP.Symplectic.SelectedParameter

/-! Selection on two successive relative parabolics at a fixed ambient type. -/
noncomputable section
open Langlands.HarishChandra

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 275000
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

/-- Insert a proper grading between two specified Levi data. Both
relative constituents are taken with the same original compact type.
In particular, the outer constituent is fixed before the intermediate
grading is chosen. -/
theorem selected_between {X : HC.{0} ρP.pair} (I : ABPTV.BottomLayerInput C X)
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
      ∃ (ht : T.ContainsLambdaAParabolic I.lambdaA)
        (N : NestedNormalizedParabolicData Q U) (M : NestedNormalizedParabolicData U R),
        let Y := T.selectedAtFineParameter (C.onGrading a ha hn I ht) h23
        C.includeCompact T.compactGrading = H ∧
        RelativePacketSubquotient N T (I.lambdaA - U.rhoU.comp T.includeCompact)
          Z.inducing Y.inducing ∧
        RelativePacketSubquotient M V (I.lambdaA - R.rhoU.comp V.includeCompact)
          Y.inducing W.inducing := by
  obtain ⟨a,ha,hn,ht,N,he,_⟩ := C.selected_at_grading I Z h23 H hr hre hl hp
  let T := C.atWeight a ha hn
  let V := C.atWeight b hb hne
  let J := C.onGrading a ha hn I ht
  have hsign : ∀ α : Q.C.h.root, 0 ≤ (α.val (C.includeCompact
      (C.projectedParameterCompactGrading a))).re →
        0 ≤ (α.val (C.includeCompact (C.projectedParameterCompactGrading b))).re := by
    intro α h
    apply hu
    exact h.trans_eq (congrArg (fun z : Q.C.h ↦ (α.val z).re) he)
  obtain ⟨M⟩ := C.projected_nesting a b ha hn hb hne hsign
  let Y := T.selectedAtFineParameter J h23
  have hY := N.selected_relative C T J Z Y h23 I.projection I.contains
  have hM := M.selected_relative T V (C.onGrading b hb hne I hc)
    Y W h23 J.projection J.contains
  exact ⟨a, ha, hn, ht, N, M, he, hY, hM⟩

end BottomLayerCartan

end ClassicalFPP
