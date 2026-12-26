import SharedGK.BottomLayerMap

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
local notation "F" => leviIdentity Q C.levi_isLinearlyReductive
local notation "A" => rightInduction Q C.ambient_isLinearlyReductive C.levi_isLinearlyReductive Q.degree

/-- Regard an admissible finitely generated Levi module as an object
of the Serre subcategory. Its underlying object is the one used by induction. -/
abbrev realizeLevi (Z : GKModule.{0} Q.leviPair) (hZ : Z.IsHarishChandra) : HC.{0} J :=
  ⟨(F).functor.obj Z, (GKModule.realize_hc L Z).mpr hZ⟩

private theorem simpleLevi {Z : GKModule.{0} Q.leviPair} (hZ : Z.IsHarishChandra)
    (hs : (Z.joint L).JointlyIrreducible) : Simple (realizeLevi C Z hZ) := by
  rw [HC.simple_iff, GK.simple_iff]
  change ((F).functor.obj Z).toJointRepresentation.JointlyIrreducible
  rwa [levi_joint]

private theorem isoLevi {Z W : GKModule.{0} Q.leviPair}
    (hZ : Z.IsHarishChandra) (hW : W.IsHarishChandra)
    (he : (Z.joint L).IsIsomorphic (W.joint L)) :
    Nonempty (realizeLevi C Z hZ ≅ realizeLevi C W hW) := by
  have h : Nonempty ((F).functor.obj Z ≅ (F).functor.obj W) := by
    rwa [GK.nonempty_iso_iff, levi_joint, levi_joint]
  exact h.map (fun e ↦ (harishChandra J).isoMk e)

set_option maxHeartbeats 420000 in
/-- The inducing object is unique up to isomorphism in the Harish-Chandra
subcategory. The selected simple constituent is unique among all algebraic
subquotients containing the prescribed type. The simultaneous comparison
of forms takes place in the image of the compact map in this quotient. -/
def SelectedHC (Y : HC.{0} H) (δ : CompactType A₀) (μ a : C.Weight) : Prop :=
  let X := HarishChandraAction.fromJoint (P := P) R Y.obj.toJointRepresentation
    (Y.obj.isHC_iff.mp Y.property)
  ∃ Z : CorrespondingLeviDatum C X μ a,
    let W := realizeLevi C Z.inducing Z.harishChandra
    let M := (A).obj W.obj
    Simple W ∧ Y.obj.IsSubquotient M ∧
      Y.obj.toJointRepresentation.ContainsType ((R).action δ.action) ∧
      JointHermiticity R Y.obj.toJointRepresentation (Y.obj.isHC_iff.mp Y.property) Z ∧
      JointSignatures R L Y.obj.toJointRepresentation (Y.obj.isHC_iff.mp Y.property) Z
        (selectedImage C Z.realization) ∧
      (∀ T : CorrespondingLeviDatum C X μ a,
        Nonempty (W ≅ realizeLevi C T.inducing T.harishChandra)) ∧
      ∀ U : GK.{0} H, Simple U → U.IsSubquotient M →
        U.toJointRepresentation.ContainsType ((R).action δ.action) → Nonempty (Y.obj ≅ U)

set_option maxHeartbeats 550000 in
theorem selectedHC_of_statement (h23 : Theorem23Statement P) (Y : HC.{0} H)
    (δ : CompactType A₀) (μ a : C.Weight) (hs : Simple Y)
    (hl : D.IsLowestJoint R Y.obj.toJointRepresentation δ)
    (hw : D.IsHighestWeight δ μ) (ha : C.IsLambdaA μ a) (hq : C.ContainsLambdaAParabolic a) :
    SelectedHC C Y δ μ a := by
  obtain ⟨Z, _, hz, hsub, hd, herm, sig, ui, us⟩ :=
    selected_on_points h23 C Y.obj.toJointRepresentation (Y.obj.isHC_iff.mp Y.property)
      δ μ a ((GK.simple_iff _).mp ((HC.simple_iff _).mp hs)) hl hw ha hq
  let W := realizeLevi C Z.inducing Z.harishChandra
  have simpleW : Simple W := simpleLevi C Z.harishChandra hz
  refine ⟨Z, simpleW, (GK.isSubquotient_iff Y.obj ((A).obj W.obj)).mpr hsub, hd, herm,
    ?_, ?_, ?_⟩
  · rw [selectedImage_eq]
    exact sig
  · intro T
    exact isoLevi C Z.harishChandra T.harishChandra (ui T)
  intro U hU hi hδ
  exact (GK.nonempty_iso_iff Y.obj U).mpr
    (us U.toJointRepresentation ((GK.simple_iff _).mp hU)
      ((GK.isSubquotient_iff _ _).mp hi) hδ)

end ClassicalFPP.ABPTV
