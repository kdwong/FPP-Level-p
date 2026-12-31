import SharedGK.Modules.Basic
import AlgebraicFPP.SelectionAtProjection

/-! The parameter of a fixed compact projection is unchanged on every enclosing parabolic. -/
noncomputable section
open Langlands.HarishChandra

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false
set_option Elab.async false

namespace ClassicalFPP.BottomLayerCartan

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)


open private selected_parameter_eq from AlgebraicFPP.FineParameter

variable {X : HC.{0} ρP.pair} {h23 : ABPTV.Theorem23Statement P}
  {μ : CompactType A₀} {w u : C.Weight} {ψ : Module.Dual ℂ Q.C.h}

omit [Q.ambientPair.Presentation] in
theorem projection_dominant (h : C.SelectedAtProjection X h23 μ w u ψ) :
    C.Dominant (fun _ ↦ True) u ∧ u ≠ 0 := by
  obtain ⟨z,hz,hnz,hu,hn,_⟩ := h
  exact ⟨hu,hn⟩


def OnFineLevi (C : BottomLayerCartan D Q) (X : HC.{0} ρP.pair)
    (h23 : ABPTV.Theorem23Statement P) (μ : CompactType A₀)
    (w u : C.Weight) (ψ : Module.Dual ℂ Q.C.h) : Prop :=
  letI : Q.ambientPair.Presentation := ABPTV.leviGroupPresentation Q C.levi_isLinearlyReductive
  ∃ J : ABPTV.BottomLayerInput C X, J.lowestType = μ ∧ J.weight = w ∧ J.lambdaA = u ∧
    ψ = @Add.add (Module.Dual ℂ Q.C.h) inferInstance (J.selectedLevi h23).parameter Q.rhoU

omit [Q.ambientPair.Presentation] in
theorem selection_iff_canonical : C.SelectedAtFine X h23 μ w u ψ ↔
    ∃ (hu : C.Dominant (fun _ ↦ True) u) (hn : u ≠ 0),
      (C.atWeight u hu hn).OnFineLevi X h23 μ w u ψ := Iff.rfl

theorem selection_iff_base
    (b : C.Weight) (hb : C.Dominant (fun _ ↦ True) b) (hnb : b ≠ 0) :
    (C.atWeight b hb hnb).SelectedAtFine X h23 μ w u ψ ↔ C.SelectedAtFine X h23 μ w u ψ := by
  refine Iff.trans ((C.atWeight b hb hnb).selection_iff_canonical (X := X) (h23 := h23)
    (μ := μ) (w := w) (u := u) (ψ := ψ)) ?_
  refine Iff.trans ?_ (C.selection_iff_canonical (X := X) (h23 := h23) (μ := μ)
    (w := w) (u := u) (ψ := ψ)).symm
  apply exists_congr
  intro hu
  apply exists_congr
  intro hn
  let U := C.projectedParameterParabolic u hu hn
  exact iff_of_eq (congrArg (fun T : BottomLayerCartan D U ↦ OnFineLevi T X h23 μ w u ψ)
    (C.atWeight_twice u b hu hn hb hnb))

theorem fine_change (h : C.SelectedAtProjection X h23 μ w u ψ)
    (b : C.Weight) (hb : C.Dominant (fun _ ↦ True) b) (hnb : b ≠ 0) :
    (C.atWeight b hb hnb).SelectedAtFine X h23 μ w u ψ := by
  obtain ⟨z,hz,hnz,hf⟩ := h
  exact (C.selection_iff_base b hb hnb).mpr ((C.selection_iff_base z hz hnz).mp hf)

theorem projection_inside (h : C.SelectedAtFine X h23 μ w u ψ)
    (hc : C.ContainsLambdaAParabolic u) :
    ∃ I : ABPTV.BottomLayerInput C X,
      I.lowestType = μ ∧ I.weight = w ∧ I.lambdaA = u ∧ C.fineParameter I h23 = ψ := by
  obtain ⟨hu,hn,J,ht,hw,he,rfl⟩ := h
  let I : ABPTV.BottomLayerInput C X :=
    { lowestType := J.lowestType
      weight := J.weight
      lambdaA := u
      irreducible := J.irreducible
      lowest := J.lowest
      highest := J.highest
      dominant := J.dominant
      projection := Eq.mp (congrArg (C.IsLambdaA J.weight) he) J.projection
      contains := hc }
  refine ⟨I,ht,hw,rfl,?_⟩
  have hJ := selected_parameter_eq _ (C.atProjection I) h23 J rfl rfl rfl he.symm
  exact congrArg (fun v : Module.Dual ℂ Q.C.h ↦ @Add.add (Module.Dual ℂ Q.C.h) inferInstance v (C.projectedParameterParabolic u hu hn).rhoU) hJ

theorem projection_between (h : C.SelectedAtProjection X h23 μ w u ψ)
    (b : C.Weight) (hb : C.Dominant (fun _ ↦ True) b) (hnb : b ≠ 0)
    (hc : (C.atWeight b hb hnb).ContainsLambdaAParabolic u) :
    ∃ I : ABPTV.BottomLayerInput (C.atWeight b hb hnb) X,
      I.lowestType = μ ∧ I.weight = w ∧ I.lambdaA = u ∧
      (C.atWeight b hb hnb).fineParameter I h23 = ψ :=
  (C.atWeight b hb hnb).projection_inside (C.fine_change h b hb hnb) hc

#print axioms projection_between
end ClassicalFPP.BottomLayerCartan
