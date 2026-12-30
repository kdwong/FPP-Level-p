import AlgebraicFPP.GradedCartan
import AlgebraicFPP.Symplectic.NestedRelativeData
import AlgebraicFPP.Symplectic.RelativeSelection

/-! The selected constituent at an intermediate grading, on the original Cartan. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1650000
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

/-- A sign-preserving coarsening carries every root of the original Levi
to degree zero. The initial and final parabolics therefore determine
normalized induction in stages. -/
theorem nested_at_grading (H : Q.C.h)
    (hle : ∀ α : Q.C.h.root, 0 ≤ (α.val Q.grading).re → 0 ≤ (α.val H).re)
    (b : C.Weight) (hb : C.Dominant (fun _ ↦ True) b) (hne : b ≠ 0)
    (he : C.includeCompact (C.projectedParameterCompactGrading b) = H) :
    Nonempty (NestedNormalizedParabolicData Q (C.projectedParameterParabolic b hb hne)) := by
  let U := C.projectedParameterParabolic b hb hne
  have hg : U.grading = H := he
  have hpos (α : Q.C.h.root) (h : 0 ≤ (α.val Q.grading).re) : 0 ≤ (α.val U.grading).re :=
    (hle α h).trans_eq (congrArg (fun A : Q.C.h ↦ (α.val A).re) hg.symm)
  have hzero (α : Q.C.h.root) (h : (α.val Q.grading).re = 0) :
      (α.val U.grading).re = 0 := by
    let δ := Q.C.rootSystem.reflectionPerm α α
    have hδ : Q.C.rootSystem.root δ = -Q.C.rootSystem.root α :=
      Q.C.rootSystem.root_eq_neg_iff.mpr rfl
    have hneg (A : Q.C.h) : δ.val A = -α.val A :=
      congrArg (fun w : Module.Dual ℂ Q.C.h ↦ w A) hδ
    have hn := hpos δ (by rw [hneg,Complex.neg_re,h,neg_zero])
    rw [hneg,Complex.neg_re] at hn
    exact le_antisymm (neg_nonneg.mp hn) (hpos α h.ge)
  have hpar : Q.q ≤ U.q := by
    change Q.q.toSubmodule ≤ U.q.toSubmodule
    rw [Q.parabolic_space,U.parabolic_space]
    apply sup_le_sup le_rfl
    exact iSup_le fun α ↦ iSup_le fun h ↦
      le_iSup_of_le α (le_iSup_of_le (hpos α h) le_rfl)
  have hlevi : Q.l ≤ U.l := by
    change Q.l.toSubmodule ≤ U.l.toSubmodule
    rw [Q.levi_space,U.levi_space]
    apply sup_le_sup le_rfl
    exact iSup_le fun α ↦ iSup_le fun h ↦
      le_iSup_of_le α (le_iSup_of_le (hzero α h) le_rfl)
  exact ⟨Q.nestedDataOfCartans U C rfl hpar hlevi⟩

/-- The inducing module selected at a proper coarsening is a
subquotient of normalized relative induction in the middle degree
from the prescribed fine inducing module. -/
theorem selected_at_grading {X : HC.{0} ρP.pair} (I : ABPTV.BottomLayerInput C X)
    (Z : ABPTV.CorrespondingLeviDatum C X I.weight I.lambdaA)
    (h23 : ABPTV.Theorem23Statement P)
    (H : Q.C.h) (hr : ∃ Y : P.kReal, (H : 𝔤) = Complex.I ⊗ₜ[ℝ] (Y : g₀))
    (hre : ∀ α : Q.C.h.root, (α.val H).im = 0)
    (hle : ∀ α : Q.C.h.root, 0 ≤ (α.val Q.grading).re → 0 ≤ (α.val H).re)
    (hp : nonnegativeRootSubalgebra Q.C.h H ≠ ⊤) :
    ∃ (b : C.Weight) (hb : C.Dominant (fun _ ↦ True) b) (hne : b ≠ 0),
      let U := C.projectedParameterParabolic b hb hne
      let T := C.atWeight b hb hne
      ∃ (hc : T.ContainsLambdaAParabolic I.lambdaA) (N : NestedNormalizedParabolicData Q U),
        C.includeCompact T.compactGrading = H ∧
        RelativePacketSubquotient N T (I.lambdaA - U.rhoU.comp T.includeCompact)
          Z.inducing ((C.onGrading b hb hne I hc).selectedLevi h23).inducing := by
  obtain ⟨b,hb,hnb,he⟩ := C.dominant_grading H hr hre
    (fun α hα ↦ hle α (Q.adapted α hα)) hp
  let U := C.projectedParameterParabolic b hb hnb
  let T := C.atWeight b hb hnb
  have hc : T.ContainsLambdaAParabolic I.lambdaA := by
    refine C.atWeight_contains_of_sign I.lambdaA b hb hnb ?_
    intro α hα
    have ht := hle α (I.contains α hα)
    rw [← he,C.projectedParameterCompactGrading_root,Complex.ofReal_re] at ht
    exact ht
  obtain ⟨N⟩ := C.nested_at_grading H hle b hb hnb he
  let J := C.onGrading b hb hnb I hc
  exact ⟨b,hb,hnb,hc,N,he,
    N.selected_relative C T J Z (J.selectedLevi h23) h23 I.projection I.contains⟩

end ClassicalFPP.BottomLayerCartan
