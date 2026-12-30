import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.GradedCartan
import ClassicalFPP.BottomLayerResidualShift

/-! Independence of the prescribed parameter from the choice
of the outer induction. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.BottomLayerCartan

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀

omit ρP [Q.ambientPair.Presentation] in
private theorem tangent_unique (C' : BottomLayerCartan D Q) : C.tangent = C'.tangent := by
  apply LinearMap.ext
  intro T
  apply C.compactInclusion_injective
  apply Subtype.ext
  have he (U : BottomLayerCartan D Q) :
      ((Q.compactLieAtLeviGroup C.ambientPoints).inclusion (U.tangent T) : 𝔤) =
        ((T : P.k) : 𝔤) :=
    (DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion C.ambientPoints) _).trans
      ((DFunLike.congr_fun Q.levi_inclusion _).symm.trans (U.tangent_eq T))
  exact (he C).trans (he C').symm

omit ρP [Q.ambientPair.Presentation] in
private theorem same_cartan (C' : BottomLayerCartan D Q)
    (hi : C.includeCompact = C'.includeCompact) (hp : C.projectCompact = C'.projectCompact)
    (hg : C.compactGrading = C'.compactGrading) (he : C.positiveElement = C'.positiveElement)
    (hf : C.form = C'.form) : C = C' := by
  have ht := C.tangent_unique C'
  cases C
  cases C'
  rw [BottomLayerCartan.mk.injEq]
  exact ⟨hi,hp,ht,hg,he,hf⟩

/-- Replacing an outer parabolic does not alter the Cartan
at the finer grading. -/
theorem atWeight_twice (a b : C.Weight)
    (ha : C.Dominant (fun _ ↦ True) a) (hna : a ≠ 0)
    (hb : C.Dominant (fun _ ↦ True) b) (hnb : b ≠ 0) :
    (C.atWeight b hb hnb).atWeight a ha hna = C.atWeight a ha hna :=
  same_cartan _ _ rfl rfl rfl rfl rfl

variable {X : HC.{0} ρP.pair} (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)

private theorem selected_parameter_eq {C' : BottomLayerCartan D Q}
    (I' : ABPTV.BottomLayerInput C' X)
    (he : C = C') (ht : I.lowestType = I'.lowestType)
    (hw : I.weight = I'.weight) (ha : I.lambdaA = I'.lambdaA) :
    (I.selectedLevi h23).parameter = (I'.selectedLevi h23).parameter := by
  subst C'
  have hi : I = I' := by
    cases I
    cases I'
    rw [ABPTV.BottomLayerInput.mk.injEq]
    exact ⟨ht,hw,ha⟩
  rw [hi]

local notation "Q₁" => C.projectedParameterParabolic I.lambdaA I.projection.2.1
  (C.ne_zero_of_containsLambdaAParabolic I.lambdaA I.contains)

/-- The parameter on the full Cartan from the canonical fine parabolic. -/
def fineParameter : Module.Dual ℂ Q.C.h :=
  @Add.add (Module.Dual ℂ Q.C.h) inferInstance
    ((C.atProjection I).selectedLevi h23).parameter (Q₁).rhoU

theorem fineParameter_onGrading (b : C.Weight)
    (hb : C.Dominant (fun _ ↦ True) b) (hnb : b ≠ 0)
    (hc : (C.atWeight b hb hnb).ContainsLambdaAParabolic I.lambdaA) :
    (C.atWeight b hb hnb).fineParameter (C.onGrading b hb hnb I hc) h23 =
      C.fineParameter I h23 := by
  let T := C.atWeight b hb hnb
  let J := C.onGrading b hb hnb I hc
  have he := selected_parameter_eq _ (T.atProjection J) h23 (C.atProjection I)
    (C.atWeight_twice I.lambdaA b I.projection.2.1
      (C.ne_zero_of_containsLambdaAParabolic I.lambdaA I.contains) hb hnb) rfl rfl rfl
  exact congrArg (fun v : Module.Dual ℂ (Q₁).C.h ↦ v + (Q₁).rhoU) he

end ClassicalFPP.BottomLayerCartan
