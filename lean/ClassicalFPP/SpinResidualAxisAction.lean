import ClassicalFPP.SpinResidualVolumeTransport
import ClassicalFPP.SpinResidualVolumeLabels
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSpinVolumeLabels

noncomputable section

open CliffordAlgebra Module Langlands.RealCoveringGroups

namespace ClassicalFPP.SpinClifford

variable {I : Type} [Fintype I] [LinearOrder I]
  {X : Type*} [AddCommGroup X] [Module ℂ X] [Nontrivial X]
  (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X)
  (hF : Function.Surjective (F.comp (CliffordAlgebra.even (form I)).val))
  (ho : Odd (Fintype.card I)) (i₀ : I)

include hF ho

theorem axisInvolution_commute_residualEven
    (a : CliffordAlgebra.even (form ↥(({i₀} : Finset I)ᶜ))) :
    Commute (axisInvolution F i₀) (residualCoordinateAction F i₀ a.val) := by
  let A := residualCoordinateAction F i₀
  have hc : Commute (volume A) (A a.val) :=
    (normalizedCoordinateCliffordVolume_commute_even _ _ form_ortho a.val a.property).map
      A.toMonoidHom
  have hP : residualVolumeScalar F hF i₀ • volume A = axisInvolution F i₀ := by
    rw [volume_residualCoordinateAction, residualVolume_eq_smul_axis F hF ho,
      smul_smul, residualVolumeScalar_sq, one_smul]
  change axisInvolution F i₀ * A a.val = A a.val * axisInvolution F i₀
  rw [← hP, smul_mul_assoc, mul_smul_comm, hc.eq]

private theorem residualEven_mem_axis (ε : ℂ)
    (a : CliffordAlgebra.even (form ↥(({i₀} : Finset I)ᶜ)))
    {x : X} (hx : x ∈ (axisSubrepresentation F i₀ ε).toSubmodule) :
    residualCoordinateAction F i₀ a.val x ∈ (axisSubrepresentation F i₀ ε).toSubmodule := by
  have hc := axisInvolution_commute_residualEven F hF ho i₀ a
  have hx' : axisInvolution F i₀ x = ε • x := Module.End.mem_eigenspace_iff.mp hx
  apply Module.End.mem_eigenspace_iff.mpr
  change axisInvolution F i₀ (residualCoordinateAction F i₀ a.val x) =
    ε • residualCoordinateAction F i₀ a.val x
  calc
    _ = residualCoordinateAction F i₀ a.val (axisInvolution F i₀ x) := LinearMap.congr_fun hc.eq x
    _ = _ := by rw [hx', map_smul]

set_option backward.isDefEq.respectTransparency false in
/-- The complementary even Clifford algebra acts on the original axis eigenspace. -/
def residualAxisEvenAction (ε : ℂ) :
    CliffordAlgebra.even (form ↥(({i₀} : Finset I)ᶜ)) →ₐ[ℂ]
      Module.End ℂ (axisSubrepresentation F i₀ ε).toSubmodule := by
  let W := (axisSubrepresentation F i₀ ε).toSubmodule
  let A := residualCoordinateAction F i₀
  let G (a : CliffordAlgebra.even (form ↥(({i₀} : Finset I)ᶜ))) : Module.End ℂ W :=
    ((A a.val).comp W.subtype).codRestrict W
      (fun x ↦ residualEven_mem_axis F hF ho i₀ ε a x.property)
  exact
    { toFun := G
      map_one' := LinearMap.ext fun v ↦ Subtype.ext (LinearMap.congr_fun A.map_one v.val)
      map_zero' := LinearMap.ext fun v ↦ Subtype.ext (LinearMap.congr_fun A.map_zero v.val)
      map_add' := fun a b ↦ LinearMap.ext fun v ↦
        Subtype.ext (LinearMap.congr_fun (A.map_add a.val b.val) v.val)
      map_mul' := fun a b ↦ LinearMap.ext fun v ↦
        Subtype.ext (LinearMap.congr_fun (A.map_mul a.val b.val) v.val)
      commutes' := fun c ↦ LinearMap.ext fun v ↦
        Subtype.ext (congrArg (fun T : Module.End ℂ X ↦ T v.val) (A.commutes c)) }

@[simp] theorem residualAxisEvenAction_apply_val (ε : ℂ)
    (a : CliffordAlgebra.even (form ↥(({i₀} : Finset I)ᶜ)))
    (x : (axisSubrepresentation F i₀ ε).toSubmodule) :
    (residualAxisEvenAction F hF ho i₀ ε a x).val =
      residualCoordinateAction F i₀ a.val x.val := rfl

omit hF in
theorem residualCoordinate_even : Even (Fintype.card ↥(({i₀} : Finset I)ᶜ)) := by
  rw [Fintype.card_coe, coordinateHyperplane_card]
  obtain ⟨r, hr⟩ := ho
  exact ⟨r, by omega⟩

/-- The original axis label has precisely the previously determined volume sign. -/
theorem residualAxisEvenAction_volume (ε : ℂ) :
    residualAxisEvenAction F hF ho i₀ ε
      (typeBEvenNormalizedVolume (form_ortho (I := ↥(({i₀} : Finset I)ᶜ)))
        (residualCoordinate_even ho i₀)) =
      (residualVolumeScalar F hF i₀ * ε) • 1 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [residualAxisEvenAction_apply_val, typeBEvenNormalizedVolume_val]
  change volume (residualCoordinateAction F i₀) x.val =
    (residualVolumeScalar F hF i₀ * ε) • x.val
  rw [volume_residualCoordinateAction, residualVolume_eq_smul_axis F hF ho,
    LinearMap.smul_apply, Module.End.mem_eigenspace_iff.mp x.property, smul_smul]

end ClassicalFPP.SpinClifford
