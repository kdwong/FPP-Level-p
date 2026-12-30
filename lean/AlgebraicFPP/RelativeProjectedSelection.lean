import AlgebraicFPP.ProjectedRootContainment
import SharedGK.Modules.Basic
import AlgebraicFPP.ProjectedNesting
import AlgebraicFPP.Symplectic.NestedAtGrading
import AlgebraicFPP.Symplectic.SelectedParameter

noncomputable section
open Langlands.HarishChandra

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 165000
set_option diagnostics true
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

/-- Relative selection for two specified projected parabolics. -/
private theorem selected_relative_at_weights {X : HC.{0} ρP.pair}
    (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)
    (y w : C.Weight) (hy : C.Dominant (fun _ ↦ True) y) (hny : y ≠ 0)
    (hw : C.Dominant (fun _ ↦ True) w) (hn : w ≠ 0)
    (ht : (C.atWeight y hy hny).ContainsLambdaAParabolic I.lambdaA)
    (hc : (C.atWeight w hw hn).ContainsLambdaAParabolic I.lambdaA)
    (Y : ABPTV.CorrespondingLeviDatum (C.atWeight y hy hny) X I.weight I.lambdaA)
    (W : ABPTV.CorrespondingLeviDatum (C.atWeight w hw hn) X I.weight I.lambdaA)
    (hu : ∀ γ : Q.C.h.root, 0 ≤ (C.root γ (C.projectedParameterCompactGrading y)).re →
      0 ≤ (C.root γ (C.projectedParameterCompactGrading w)).re) :
    ∃ M : NestedNormalizedParabolicData (C.projectedParameterParabolic y hy hny)
        (C.projectedParameterParabolic w hw hn),
      RelativePacketSubquotient M (C.atWeight w hw hn)
        (I.lambdaA - (C.projectedParameterParabolic w hw hn).rhoU.comp
          (C.atWeight w hw hn).includeCompact)
        Y.inducing W.inducing := by
  have hsign : ∀ γ : Q.C.h.root, 0 ≤ (γ.val (C.includeCompact
      (C.projectedParameterCompactGrading y))).re →
      0 ≤ (γ.val (C.includeCompact (C.projectedParameterCompactGrading w))).re := by
    intro γ hγ
    exact hu γ hγ
  let T := C.atWeight y hy hny
  let V := C.atWeight w hw hn
  let J := C.onGrading y hy hny I ht
  let K := C.onGrading w hw hn I hc
  refine (C.projected_nesting y w hy hny hw hn hsign).elim ?_
  intro M
  have hpacket := M.selected_relative T V K Y W h23 J.projection J.contains
  exact ⟨M,hpacket⟩

/-- The root inequalities for a refinement place the fine constituent
in the relative packet of the prescribed outer constituent. -/
theorem selection_at_refinement {X : HC.{0} ρP.pair} (I : ABPTV.BottomLayerInput C X)
    (h23 : ABPTV.Theorem23Statement P) (E : D.h → Prop)
    (w : C.Weight) (hw : C.Dominant (fun _ ↦ True) w) (hn : w ≠ 0)
    (hc : (C.atWeight w hw hn).ContainsLambdaAParabolic I.lambdaA)
    (W : ABPTV.CorrespondingLeviDatum (C.atWeight w hw hn) X I.weight I.lambdaA)
    (hr : ∃ y : C.Weight, C.Dominant (fun _ ↦ True) y ∧ y ≠ 0 ∧
      E (C.projectedParameterCompactGrading y) ∧
      (∀ γ : Q.C.h.root, 0 ≤ (γ.val Q.grading).re →
        0 ≤ (C.root γ (C.projectedParameterCompactGrading y)).re) ∧
      ∀ γ : Q.C.h.root, 0 ≤ (C.root γ (C.projectedParameterCompactGrading y)).re →
        0 ≤ (C.root γ (C.projectedParameterCompactGrading w)).re) :
    ∃ (y : C.Weight) (hy : C.Dominant (fun _ ↦ True) y) (hny : y ≠ 0),
      let V := C.atWeight w hw hn
      let T := C.atWeight y hy hny
      ∃ (ht : T.ContainsLambdaAParabolic I.lambdaA)
        (M : NestedNormalizedParabolicData (C.projectedParameterParabolic y hy hny)
          (C.projectedParameterParabolic w hw hn)),
        let Y := T.selectedAtFineParameter (C.onGrading y hy hny I ht) h23
        E T.compactGrading ∧
        RelativePacketSubquotient M V
          (I.lambdaA - (C.projectedParameterParabolic w hw hn).rhoU.comp V.includeCompact)
          Y.inducing W.inducing := by
  obtain ⟨y,hy,hny,he,hl,hu⟩ := hr
  let T := C.atWeight y hy hny
  have ht : T.ContainsLambdaAParabolic I.lambdaA :=
    C.projected_contains_of_root_signs I.lambdaA y hy hny I.contains hl
  let T₀ := C.atWeight y hy hny
  let J := C.onGrading y hy hny I ht
  let Y := T₀.selectedAtFineParameter J h23
  obtain ⟨M,hM⟩ := selected_relative_at_weights C I h23 y w hy hny hw hn ht hc Y W hu
  exact ⟨y,hy,hny,ht,M,he,hM⟩

end BottomLayerCartan
end ClassicalFPP
