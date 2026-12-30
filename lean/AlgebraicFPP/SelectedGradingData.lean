import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.NestedAtGrading

noncomputable section
open Langlands.HarishChandra

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP.BottomLayerCartan

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀

open SectionFour

open ABPTV


attribute [local instance 100] LieRing.ofAssociativeRing

/-- The selected relative constituent on a specified grading, retaining
the ambient lowest type, its weight and its projected weight. -/
theorem selected_grading_data {X : HC.{0} ρP.pair} (I : ABPTV.BottomLayerInput C X)
    (Z : ABPTV.CorrespondingLeviDatum C X I.weight I.lambdaA)
    (h23 : ABPTV.Theorem23Statement P)
    (H : Q.C.h) (hr : ∃ Y : P.kReal, (H : 𝔤) = Complex.I ⊗ₜ[ℝ] (Y : g₀))
    (hre : ∀ α : Q.C.h.root, (α.val H).im = 0)
    (hle : ∀ α : Q.C.h.root, 0 ≤ (α.val Q.grading).re → 0 ≤ (α.val H).re)
    (hp : nonnegativeRootSubalgebra Q.C.h H ≠ ⊤)
    (E F : D.h → Prop) (he : ∀ x, C.includeCompact x = H → E x)
    (hf : ∀ x, C.includeCompact x = H → F x) :
    ∃ (B' : Type) (_ : CommRing B') (_ : HopfAlgebra ℂ B')
      (U : ProperThetaStableParabolic P B') (inst : U.ambientPair.Presentation),
      letI := inst
      ∃ (T : BottomLayerCartan D U) (J : ABPTV.BottomLayerInput T X)
        (N : NestedNormalizedParabolicData Q U),
        J.lowestType = I.lowestType ∧ J.weight = I.weight ∧ J.lambdaA = I.lambdaA ∧
        E T.compactGrading ∧ F T.compactGrading ∧
        RelativePacketSubquotient N T (I.lambdaA - U.rhoU.comp T.includeCompact)
          Z.inducing (J.selectedLevi h23).inducing := by
  obtain ⟨b,hb,hn,hc,N,hg,hs⟩ := C.selected_at_grading I Z h23 H hr hre hle hp
  let U := C.projectedParameterParabolic b hb hn
  let T := C.atWeight b hb hn
  let J := C.onGrading b hb hn I hc
  exact ⟨_,inferInstance,inferInstance,U,inferInstance,T,J,N,rfl,rfl,rfl,he _ hg,hf _ hg,hs⟩

end ClassicalFPP.BottomLayerCartan
