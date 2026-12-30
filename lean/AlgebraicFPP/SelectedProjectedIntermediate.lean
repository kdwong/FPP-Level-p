import SharedGK.Modules.Basic
import AlgebraicFPP.SelectedIntermediateParameter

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

/-- Relative induction between two projected parabolics through an
intermediate grading, with all three Cartans defined from the same
initial Cartan. -/
theorem selected_between_projected
    {X : HC.{0} ρP.pair} (I : ABPTV.BottomLayerInput C X)
    (h23 : ABPTV.Theorem23Statement P)
    (a : C.Weight) (ha : C.Dominant (fun _ ↦ True) a) (ha₀ : a ≠ 0)
    (hA : (C.atWeight a ha ha₀).ContainsLambdaAParabolic I.lambdaA)
    (Z : ABPTV.CorrespondingLeviDatum (C.atWeight a ha ha₀) X I.weight I.lambdaA)
    (b : C.Weight) (hb : C.Dominant (fun _ ↦ True) b) (hb₀ : b ≠ 0)
    (hB : (C.atWeight b hb hb₀).ContainsLambdaAParabolic I.lambdaA)
    (W : ABPTV.CorrespondingLeviDatum (C.atWeight b hb hb₀) X I.weight I.lambdaA)
    (H : Q.C.h) (hr : ∃ Y : P.kReal, (H : 𝔤) = Complex.I ⊗ₜ[ℝ] (Y : g₀))
    (hre : ∀ α : Q.C.h.root, (α.val H).im = 0)
    (hl : ∀ α : Q.C.h.root, 0 ≤ (α.val (C.includeCompact (C.projectedParameterCompactGrading a))).re →
      0 ≤ (α.val H).re)
    (hu : ∀ α : Q.C.h.root, 0 ≤ (α.val H).re →
      0 ≤ (α.val (C.includeCompact (C.projectedParameterCompactGrading b))).re)
    (hp : nonnegativeRootSubalgebra Q.C.h H ≠ ⊤)
    (E : D.h → Prop) (hE : ∀ x, C.includeCompact x = H → E x) :
    ∃ (c : C.Weight) (hc : C.Dominant (fun _ ↦ True) c) (hn : c ≠ 0),
      let Q₁ := C.projectedParameterParabolic a ha ha₀
      let Q₂ := C.projectedParameterParabolic c hc hn
      let Q₃ := C.projectedParameterParabolic b hb hb₀
      let T := C.atWeight c hc hn
      let V := C.atWeight b hb hb₀
      ∃ (Y : CorrespondingLeviDatum T X I.weight I.lambdaA)
        (N : NestedNormalizedParabolicData Q₁ Q₂) (M : NestedNormalizedParabolicData Q₂ Q₃),
        E T.compactGrading ∧
        Y.parameter + Q₂.rhoU = C.fineParameter I h23 ∧
        RelativePacketSubquotient N T (I.lambdaA - Q₂.rhoU.comp T.includeCompact)
          Z.inducing Y.inducing ∧
        RelativePacketSubquotient M V (I.lambdaA - Q₃.rhoU.comp V.includeCompact)
          Y.inducing W.inducing := by
  obtain ⟨c,hc,hn,he⟩ := C.dominant_grading H hr hre
    (fun α hα ↦ hl α ((ha.2 α trivial hα).trans_eq
      (((congrArg Complex.re (C.projectedParameterCompactGrading_root a α)).trans
        (Complex.ofReal_re _)).symm))) hp
  let A := C.atWeight a ha ha₀
  let T := C.atWeight c hc hn
  let B := C.atWeight b hb hb₀
  have hT : T.ContainsLambdaAParabolic I.lambdaA := by
    apply C.atWeight_contains_of_sign I.lambdaA c hc hn
    intro α hα
    have h₁ := hl α (hA α hα)
    have h₂ := (congrArg (fun D : Q.C.h ↦ (α.val D).re) he).symm
    have h₃ := (congrArg Complex.re (C.projectedParameterCompactGrading_root c α)).trans
      (Complex.ofReal_re _)
    exact h₁.trans_eq (h₂.trans h₃)
  obtain ⟨N⟩ := C.projected_nesting a c ha ha₀ hc hn
    (fun α hα ↦ (hl α hα).trans_eq (congrArg (fun D : Q.C.h ↦ (α.val D).re) he).symm)
  obtain ⟨M⟩ := C.projected_nesting c b hc hn hb hb₀
    (fun α hα ↦ hu α (hα.trans_eq (congrArg (fun D : Q.C.h ↦ (α.val D).re) he)))
  let J := C.onGrading c hc hn I hT
  let Y := T.selectedAtFineParameter J h23
  let J₁ := C.onGrading a ha ha₀ I hA
  let J₃ := C.onGrading b hb hb₀ I hB
  have hN := N.selected_relative A T J Z Y h23 J₁.projection J₁.contains
  have hM := M.selected_relative T B J₃ Y W h23 J.projection J.contains
  have hs := (T.selected_parameter_shift J h23).trans (C.fineParameter_onGrading I h23 c hc hn hT)
  exact ⟨c,hc,hn,Y,N,M,hE _ he,hs,hN,hM⟩

end BottomLayerCartan
end ClassicalFPP
