import AlgebraicFPP.FineParameter

/-! The selected infinitesimal parameter at the parabolic determined by the projected weight. -/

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


variable (X : HC.{0} ρP.pair) (h23 : ABPTV.Theorem23Statement P)

/-- The parameter of the inducing constituent at the parabolic of
the projected weight, with the half sum of its radical restored. -/
def SelectedAtFine (μ : CompactType A₀) (w a : C.Weight)
    (ψ : Module.Dual ℂ Q.C.h) : Prop :=
  ∃ (ha : C.Dominant (fun _ ↦ True) a) (hna : a ≠ 0)
    (J : ABPTV.BottomLayerInput (C.atWeight a ha hna) X),
    J.lowestType = μ ∧ J.weight = w ∧ J.lambdaA = a ∧
      ψ = @Add.add (Module.Dual ℂ Q.C.h) inferInstance (J.selectedLevi h23).parameter
        (C.projectedParameterParabolic a ha hna).rhoU

variable {X}

theorem selectedAtFine_of_input (I : ABPTV.BottomLayerInput C X) :
    C.SelectedAtFine X h23 I.lowestType I.weight I.lambdaA (C.fineParameter I h23) :=
  ⟨I.projection.2.1, C.ne_zero_of_containsLambdaAParabolic I.lambdaA I.contains,
    C.atProjection I, rfl, rfl, rfl, rfl⟩

variable (X)

/-- The fine parabolic is taken inside the grading of the given
constituent. Its Cartan agrees with that of the single projection
by `atWeight_twice`. -/
def SelectedAtProjection (μ : CompactType A₀) (w a : C.Weight)
    (ψ : Module.Dual ℂ Q.C.h) : Prop :=
  ∃ (b : C.Weight) (hb : C.Dominant (fun _ ↦ True) b) (hnb : b ≠ 0),
    (C.atWeight b hb hnb).SelectedAtFine X h23 μ w a ψ

variable {X}

/-- The fine parameter of a selected constituent on an intermediate
grading is a parameter of the same compact type at its own projection. -/
theorem selectedAtProjection_of_grading
    (b : C.Weight) (hb : C.Dominant (fun _ ↦ True) b) (hnb : b ≠ 0)
    (I : ABPTV.BottomLayerInput (C.atWeight b hb hnb) X) :
    C.SelectedAtProjection X h23 I.lowestType I.weight I.lambdaA
      ((C.atWeight b hb hnb).fineParameter I h23) :=
  ⟨b,hb,hnb,(C.atWeight b hb hnb).selectedAtFine_of_input h23 I⟩

end ClassicalFPP.BottomLayerCartan
