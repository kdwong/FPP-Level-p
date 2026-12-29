import SharedGK.Modules.Basic
import SharedGK.BottomLayer.BottomLayerMap

/-! Theorem 2.3 for objects of the common Harish-Chandra category. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (C : BottomLayerCartan D Q)

local notation "H" => ambient P C.ambient_isLinearlyReductive
local notation "J" => levi Q C.levi_isLinearlyReductive
local notation "R" => ambientPresentation P C.ambient_isLinearlyReductive
local notation "L" => leviPresentation Q C.levi_isLinearlyReductive
local notation "A" => rightInduction Q C.ambient_isLinearlyReductive C.levi_isLinearlyReductive Q.degree

/-- The same Levi module regarded as an object of the Serre subcategory. -/
abbrev realizeLevi (Z : GK.{0} J)
    (hZ : IsHarishChandraModule J Z.compactAction Z.lieAction) : HC.{0} J :=
  ⟨Z, Z.isHC_iff.mpr hZ⟩

private theorem simpleLevi {Z : GK.{0} J}
    (hZ : IsHarishChandraModule J Z.compactAction Z.lieAction)
    (hs : Z.toJointRepresentation.JointlyIrreducible) : Simple (realizeLevi C Z hZ) :=
  (HC.simple_iff _).mpr ((GK.simple_iff _).mpr hs)

private theorem isoLevi {Z W : GK.{0} J}
    (hZ : IsHarishChandraModule J Z.compactAction Z.lieAction)
    (hW : IsHarishChandraModule J W.compactAction W.lieAction)
    (he : Z.toJointRepresentation.IsIsomorphic W.toJointRepresentation) :
    Nonempty (realizeLevi C Z hZ ≅ realizeLevi C W hW) :=
  ((GK.nonempty_iso_iff Z W).mpr he).map (fun e ↦ (harishChandra J).isoMk e)

set_option maxHeartbeats 420000 in
/-- The inducing object is unique up to isomorphism in the Harish-Chandra
subcategory. The selected simple constituent is unique among all algebraic
subquotients containing the prescribed type. The simultaneous comparison
of forms takes place in the image of the compact map in this quotient. -/
def SelectedHC (Y : HC.{0} H) (δ : CompactType A₀) (μ a : C.Weight) : Prop :=
  letI := ambientPresentation P C.ambient_isLinearlyReductive
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  ∃ Z : CorrespondingLeviDatum C Y μ a,
    let W := realizeLevi C Z.inducing Z.harishChandra
    let M := (A).obj W.obj
    Simple W ∧ Y.obj.IsSubquotient M ∧
      Y.obj.toJointRepresentation.ContainsType ((R).action δ.action) ∧
      JointHermiticity (C := C) (μ := μ) (a := a) Y Z ∧
      JointSignatures (C := C) (μ := μ) (a := a) Y Z
        (selectedImage C (X := Y) (Z := Z.inducing) Z.realization) ∧
      (∀ T : CorrespondingLeviDatum C Y μ a,
        Nonempty (W ≅ realizeLevi C T.inducing T.harishChandra)) ∧
      ∀ U : GK.{0} H, Simple U → U.IsSubquotient M →
        U.toJointRepresentation.ContainsType ((R).action δ.action) → Nonempty (Y.obj ≅ U)

set_option maxHeartbeats 550000 in
theorem selectedHC_of_statement (h23 : ∀ [r : P.pairCoordinates.Presentation], Theorem23Statement P) (Y : HC.{0} H)
    (δ : CompactType A₀) (μ a : C.Weight) (hs : Simple Y)
    (hl : D.IsLowestJoint R Y.obj.toJointRepresentation δ)
    (hw : D.IsHighestWeight δ μ) (ha : C.IsLambdaA μ a) (hq : C.ContainsLambdaAParabolic a) :
    SelectedHC C Y δ μ a := by
  letI := ambientPresentation P C.ambient_isLinearlyReductive
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  obtain ⟨Z, _, hz, hsub, hd, herm, sig, ui, us⟩ :=
    selected_on_points h23 C Y
      δ μ a ((GK.simple_iff _).mp ((HC.simple_iff _).mp hs)) hl hw ha hq
  let W := realizeLevi C Z.inducing Z.harishChandra
  have simpleW : Simple W := simpleLevi C Z.harishChandra hz
  refine ⟨Z, simpleW, (GK.isSubquotient_iff Y.obj ((A).obj W.obj)).mpr hsub, hd, herm,
    ?_, ?_, ?_⟩
  · have he := selectedImage_eq C (X := Y) (Z := Z.inducing) Z.realization
    exact Eq.mpr (congrArg (fun I : Submodule ℂ Y.obj.V ↦
      JointSignatures (C := C) (μ := μ) (a := a) Y Z I) he) sig
  · intro T
    exact isoLevi C Z.harishChandra T.harishChandra (ui T)
  intro U hU hi hδ
  exact (GK.nonempty_iso_iff Y.obj U).mpr
    (us U.toJointRepresentation ((GK.simple_iff _).mp hU)
      ((GK.isSubquotient_iff _ _).mp hi) hδ)

end ClassicalFPP.ABPTV
