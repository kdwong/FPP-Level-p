import ClassicalFPP.SectionFourPlaneProductFunctions
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.Tactic.Abel

/-! The product of the actual general linear groups acts on the
continuous based coefficient by the projective action in each variable. -/

noncomputable section

open Function
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

variable {I : Type*} [DecidableEq I] [Finite I]

local notation "G" => Matrix.GeneralLinearGroup (Fin 2) ℝ
local notation "V" => planeProductFunctions I
local notation "B" => C(I → Circle, ℂ)

private def planeCoordinatePullback (i : I) (g : G) : V →L[ℂ] B := by
  let A : C(I → Circle, I → Circle) :=
    ⟨fun x ↦ update x i (planeProjectiveCircleMap g⁻¹ (x i)), by
      have h : Continuous (fun x : I → Circle ↦ planeProjectiveCircleMap g⁻¹ (x i)) :=
        (planeProjectiveCircleMap g⁻¹).continuous.comp (continuous_apply i)
      exact (continuous_update i).comp (continuous_id.prodMk h)⟩
  let E : C(I → Circle, I → Circle) :=
    ⟨fun x ↦ update x i (planeProjectiveCircleMap g⁻¹ 1), by
      have h : Continuous (fun _ : I → Circle ↦ planeProjectiveCircleMap g⁻¹ 1) := continuous_const
      exact (continuous_update i).comp (continuous_id.prodMk h)⟩
  exact (ContinuousMap.compCLM ℂ ℂ A - ContinuousMap.compCLM ℂ ℂ E).comp (V).subtypeL

private theorem planeCoordinatePullback_apply (i : I) (g : G) (f : V) (x : I → Circle) :
    planeCoordinatePullback i g f x =
      f.val (update x i (planeProjectiveCircleMap g⁻¹ (x i))) -
        f.val (update x i (planeProjectiveCircleMap g⁻¹ 1)) := rfl

/-- Pullback in one variable followed by subtraction at its base point. -/
def planeCoordinateOperator (i : I) (g : G) : V →L[ℂ] V :=
  (planeCoordinatePullback i g).codRestrict (V) (fun f ↦ by
    constructor
    · intro x j
      rw [planeCoordinatePullback_apply, planeCoordinatePullback_apply]
      by_cases h : j = i
      · subst j
        simp only [update_self, update_idem, planeProjectiveCircleMap_neg]
        have he := f.property.1 (update x i (planeProjectiveCircleMap g⁻¹ (x i))) i
        rw [update_self, update_idem] at he
        rw [he]
      · rw [update_of_ne (Ne.symm h), update_comm h, update_comm h]
        have he (z : Circle) :
            f.val (update (update x i z) j (-x j)) = f.val (update x i z) := by
          simpa only [update_of_ne h] using f.property.1 (update x i z) j
        rw [he, he]
    · intro x j hj
      rw [planeCoordinatePullback_apply]
      by_cases h : j = i
      · subst j
        rw [hj, sub_self]
      · rw [f.property.2 _ j (by rwa [update_of_ne h]),
          f.property.2 _ j (by rwa [update_of_ne h]), sub_zero])

@[simp] theorem planeCoordinateOperator_apply (i : I) (g : G) (f : V) (x : I → Circle) :
    (planeCoordinateOperator i g f).val x =
      f.val (update x i (planeProjectiveCircleMap g⁻¹ (x i))) -
        f.val (update x i (planeProjectiveCircleMap g⁻¹ 1)) := rfl

/-- Restricting to a slice in the acted-upon variable gives exactly the
single-plane projective-line action. -/
theorem planeProductSlice_coordinateOperator (x : I → Circle) (i : I) (g : G) (f : V) :
    planeProductSlice x i (planeCoordinateOperator i g f) =
      planeProjectiveFunctionRepresentation g (planeProductSlice x i f) := by
  apply Subtype.ext
  ext z
  simp only [planeProductSlice_apply, planeCoordinateOperator_apply,
    planeProjectiveFunctionRepresentation_apply, update_self, update_idem]

private theorem planeProductSlice_ext (i : I) {f h : V}
    (he : ∀ x, planeProductSlice x i f = planeProductSlice x i h) : f = h := by
  apply Subtype.ext
  ext x
  have hx := congrArg (fun v : planeBasedEvenFunctions ↦ v.val (x i)) (he x)
  simpa only [planeProductSlice_apply, update_eq_self] using hx

/-- The actual general linear group on the specified plane acts through
bounded operators on the product coefficient. -/
def planeCoordinateAction (i : I) : Representation ℂ G V where
  toFun g := (planeCoordinateOperator i g).toLinearMap
  map_one' := by
    ext f : 1
    apply planeProductSlice_ext i
    intro x
    change planeProductSlice x i (planeCoordinateOperator i 1 f) = planeProductSlice x i f
    rw [planeProductSlice_coordinateOperator, map_one, Module.End.one_apply]
  map_mul' g h := by
    ext f : 1
    apply planeProductSlice_ext i
    intro x
    change planeProductSlice x i (planeCoordinateOperator i (g * h) f) =
      planeProductSlice x i (planeCoordinateOperator i g (planeCoordinateOperator i h f))
    rw [planeProductSlice_coordinateOperator, planeProductSlice_coordinateOperator,
      planeProductSlice_coordinateOperator, map_mul, Module.End.mul_apply]

private theorem planeCoordinateAction_commute {i j : I} (h : i ≠ j) (g k : G) :
    Commute (planeCoordinateAction i g) (planeCoordinateAction j k) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  ext x
  change (planeCoordinateOperator i g (planeCoordinateOperator j k f)).val x =
    (planeCoordinateOperator j k (planeCoordinateOperator i g f)).val x
  simp only [planeCoordinateOperator_apply, update_of_ne h, update_of_ne (Ne.symm h)]
  simp only [update_comm h]
  abel

variable [Fintype I]

/-- The actual product of the plane matrix groups acts coordinatewise. -/
def planeProductAction : Representation ℂ (I → G) V :=
  MonoidHom.noncommPiCoprod planeCoordinateAction (by
    intro i j h g k
    exact planeCoordinateAction_commute h g k)

@[simp] theorem planeProductAction_mulSingle (i : I) (g : G) :
    planeProductAction (Pi.mulSingle i g) = planeCoordinateAction i g :=
  by simpa only [planeProductAction] using
    MonoidHom.noncommPiCoprod_mulSingle (N := fun _ : I ↦ G) planeCoordinateAction i g

/-- Every operator of the product of the plane groups is continuous
in the uniform norm on the coefficient space. -/
theorem continuous_planeProductAction (g : I → G) : Continuous (planeProductAction g : V → V) := by
  have h (s : Finset I) :
      Continuous (fun v : V ↦ (s.noncommProd (fun i ↦ planeCoordinateAction i (g i))
        (fun _ _ _ _ hij ↦ planeCoordinateAction_commute hij _ _)) v) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.noncommProd_empty]
      exact (continuous_id : Continuous (id : V → V)).congr (fun _ ↦ rfl)
    | insert i s hi ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
      exact (planeCoordinateOperator i (g i)).continuous.comp ih
  simpa only [planeProductAction, MonoidHom.noncommPiCoprod_apply] using h Finset.univ

/-- The coordinate action on the product of coefficients is the
single-plane action on its designated factor. -/
theorem planeCoordinateAction_tensor (i : I) (g : G) (f : I → ↥planeBasedEvenFunctions) :
    planeCoordinateAction i g (planeProductTensor f) =
      planeProductTensor (update f i (planeProjectiveFunctionRepresentation g (f i))) := by
  apply Subtype.ext
  ext x
  have hp (u : Circle) :
      (∏ j, (f j).val (update x i u j)) =
        (f i).val u * ∏ j ∈ Finset.univ.erase i, (f j).val (x j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  change (planeCoordinateOperator i g (planeProductTensor f)).val x = _
  rw [planeCoordinateOperator_apply, planeProductTensor_apply, planeProductTensor_apply,
    planeProductTensor_apply, hp, hp]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), update_self,
    planeProjectiveFunctionRepresentation_apply, sub_mul]
  congr 1 <;> congr 1 <;> apply Finset.prod_congr rfl <;>
    intro j hj <;> rw [update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem planeProductAction_noncommProd_tensor (g : I → G) (s : Finset I)
    (f : I → ↥planeBasedEvenFunctions) :
    (s.noncommProd (fun i ↦ planeCoordinateAction i (g i))
        (fun _ _ _ _ h ↦ planeCoordinateAction_commute h _ _)) (planeProductTensor f) =
      planeProductTensor (fun i ↦ if i ∈ s then planeProjectiveFunctionRepresentation (g i) (f i) else f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi, Module.End.mul_apply,
      ih, planeCoordinateAction_tensor]
    congr 1
    funext j
    by_cases h : j = i
    · subst j
      simp [hi]
    · simp [h, update_of_ne h]

/-- On an elementary tensor the full product action is the tensor of
the original actions on the factors. -/
theorem planeProductAction_tensor (g : I → G) (f : I → ↥planeBasedEvenFunctions) :
    planeProductAction g (planeProductTensor f) =
      planeProductTensor (fun i ↦ planeProjectiveFunctionRepresentation (g i) (f i)) := by
  simpa only [planeProductAction, MonoidHom.noncommPiCoprod_apply, Finset.mem_univ, if_true] using
    planeProductAction_noncommProd_tensor g Finset.univ f

end ClassicalFPP.SectionFour.RealPlane

