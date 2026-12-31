import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFlagRefinement
import ClassicalFPP.PairCoordinateTransport
import ClassicalFPP.RelativeProjectionData
import ClassicalFPP.TensorColinearFactor

/-! Restriction of a fine parabolic to the Levi of a coarser flag. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
open LieAlgebra
variable {A B C g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    {P : GKCoordinates A g} [hP : P.Presentation]
    {Lc V : LieSubalgebra ℂ g} {Q : GKCoordinates C Lc} [hQ : Q.Presentation]
    {M : GKCoordinates B V} [hM : M.Presentation]
    (F : NormalizedData P M) (r : C →ₐc[ℂ] B)
local notation "finP" => F.parabolicData.parabolic

namespace InnerFlag

structure Compatible (I : RelativeNormalizedInductionData Q M) : Prop where
  parabolic : I.parabolic = (finP).comap Lc.incl
  projection : ∀ (x : I.parabolic) (y : finP), x.val.val = y.val →
    I.projection x = F.parabolicData.projection y
  compact : I.compact.coordinate = r

theorem relative (hFinePoints : AlgebraicPointsSeparate B)
    (ht : Lc.incl.comp (coordinateRestrictedPair Q r).inclusion = F.parabolicData.ambientPair.inclusion)
    (hLcAdjoint : (Lc.incl.toLinearMap.rTensor B).comp (coordinateRestrictedPair Q r).adjoint.coact =
      F.parabolicData.ambientPair.adjoint.coact.comp Lc.incl.toLinearMap) :
    ∃ I : RelativeNormalizedInductionData Q M, Compatible F r I := by
  classical
  have hComposeColinear {B V W Z : Type} [AddCommGroup B] [Module ℂ B]
      [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      [AddCommGroup Z] [Module ℂ Z] (f : V →ₗ[ℂ] W) (j : W →ₗ[ℂ] Z)
      {dV : V →ₗ[ℂ] V ⊗[ℂ] B} {dW : W →ₗ[ℂ] W ⊗[ℂ] B} {dZ : Z →ₗ[ℂ] Z ⊗[ℂ] B}
      (hf : (f.rTensor B).comp dV = dW.comp f)
      (hj : (j.rTensor B).comp dW = dZ.comp j) :
      ((j.comp f).rTensor B).comp dV = dZ.comp (j.comp f) := by
    rw [LinearMap.rTensor_comp, LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc,
      hj, LinearMap.comp_assoc]
  let Df := F.parabolicData.parabolic
  let Pf := F.parabolicData.parabolicPair
  let Af := F.parabolicData.ambientPair
  let Qc := coordinateRestrictedPair Q r
  let Srel := Df.comap Lc.incl
  let toFine : Srel →ₗ⁅ℂ⁆ Df :=
    { toFun v := ⟨v.val.val, v.property⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      map_lie' := rfl }
  letI : Module.Flat ℂ B :=
    @Module.Flat.of_free ℂ B _ _ _ (Module.Free.of_divisionRing ℂ B)
  have hLcTangent (D : AlgebraicGroupLieAlgebra ℂ B) :
      (Qc.inclusion D).val = Af.inclusion D := DFunLike.congr_fun ht D
  have hPfTangent (D : AlgebraicGroupLieAlgebra ℂ B) :
      (Pf.inclusion D).val = Af.inclusion D :=
    DFunLike.congr_fun F.parabolicData.parabolic_inclusion D
  have hStable (point : B →ₐ[ℂ] ℂ) (v : Lc) (hv : v ∈ Srel) :
      atPoint point Qc.adjoint v ∈ Srel := by
    let vf : Df := ⟨v.val, hv⟩
    have hc := atPoint_natural point (c := Qc.adjoint) (d := Af.adjoint)
      Lc.incl.toLinearMap hLcAdjoint v
    have hf := atPoint_natural point (c := Pf.adjoint) (d := Af.adjoint)
      Df.incl.toLinearMap F.parabolicData.parabolic_adjoint vf
    exact (congrArg (fun z : g ↦ z ∈ Df) (hc.symm.trans hf)).mpr
      (atPoint point Pf.adjoint vf).property
  let relativePair : GKCoordinates B Srel :=
    { inclusion :=
        { toLinearMap := Qc.inclusion.toLinearMap.codRestrict Srel.toSubmodule (fun D ↦ by
            change (Qc.inclusion D).val ∈ Df
            rw [hLcTangent,← hPfTangent]
            exact (Pf.inclusion D).property)
          map_lie' := fun {D E} ↦ Subtype.ext (Qc.inclusion.map_lie D E) }
      adjoint :=
        letI := Qc.adjoint
        (subcomoduleOfAlgebraicPoints hFinePoints Qc.adjoint Srel.toSubmodule hStable).instComodule }
  have hRelativeAdjoint : (Srel.incl.toLinearMap.rTensor B).comp
      relativePair.adjoint.coact = Qc.adjoint.coact.comp Srel.incl.toLinearMap :=
    letI := Qc.adjoint
    (subcomoduleOfAlgebraicPoints hFinePoints Qc.adjoint Srel.toSubmodule hStable).subtype.map_coact
  have hToFineAdjoint : (toFine.toLinearMap.rTensor B).comp
      relativePair.adjoint.coact = Pf.adjoint.coact.comp toFine.toLinearMap := by
    exact rTensor_colinear_of_injective_factor Df.incl.toLinearMap Subtype.val_injective
      toFine.toLinearMap (Lc.incl.toLinearMap.comp Srel.incl.toLinearMap)
      relativePair.adjoint.coact Pf.adjoint.coact Af.adjoint.coact rfl
      F.parabolicData.parabolic_adjoint
      (hComposeColinear Srel.incl.toLinearMap Lc.incl.toLinearMap hRelativeAdjoint hLcAdjoint)
  have hToFineTangent : toFine.comp relativePair.inclusion = Pf.inclusion := by
    apply LieHom.ext
    intro D
    exact Subtype.ext ((hLcTangent D).trans (hPfTangent D).symm)
  letI hq : Qc.Presentation := GKCoordinates.Presentation.subalgebra
    (P := Af) (U := Lc) inferInstance Qc ht hLcAdjoint
  letI hi : relativePair.Presentation := GKCoordinates.Presentation.subalgebra
    (P := Qc) (U := Srel) inferInstance relativePair (LieHom.ext fun _ ↦ rfl) hRelativeAdjoint
  let p := F.parabolicData.projection
  let hpi : (p.comp toFine).comp relativePair.inclusion = M.inclusion :=
    (congrArg p.comp hToFineTangent).trans F.parabolicData.projection_inclusion
  let hpa := hComposeColinear toFine.toLinearMap p.toLinearMap hToFineAdjoint
    F.parabolicData.projection_adjoint
  let I := relativeDataOfProjection Q M Qc (coordinatePairRestriction Q r)
    Srel relativePair rfl hRelativeAdjoint (p.comp toFine) hpi hpa hq.preservesBracket
      hi.preservesBracket hi.adjoint_differential hM.preservesBracket hM.adjoint_differential
  refine ⟨I, rfl, ?_,rfl⟩
  exact fun x y he ↦ congrArg p (show toFine x = y from Subtype.ext he)

#print axioms relative
end InnerFlag
end ClassicalFPP.SectionSeven
