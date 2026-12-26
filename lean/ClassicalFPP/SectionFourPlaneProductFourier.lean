import ClassicalFPP.SectionFourPlaneProductFunctions
import ClassicalFPP.SectionFourPlaneFourier
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Fourier coefficients in a single variable of the product coefficient. -/

noncomputable section

open Function AddCircle MeasureTheory
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

variable {I : Type*} [DecidableEq I]

local notation "T" => AddCircle (1 : ℝ)
local notation "B" => C(I → Circle, ℂ)

private local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private def planeCoordinateCurried (i : I) (f : B) : C(T, B) :=
  (f.comp ⟨fun y : T × (I → Circle) ↦ update y.2 i (toCircle y.1),
    continuous_snd.update i (continuous_toCircle.comp continuous_fst)⟩).curry

@[simp] private theorem planeCoordinateCurried_apply (i : I) (f : B) (t : T) (x : I → Circle) :
    planeCoordinateCurried i f t x = f (update x i (toCircle t)) := rfl

private theorem planeCoordinateCurried_integrable (i : I) (f : B) :
    Integrable (planeCoordinateCurried i f) haarAddCircle :=
  (map_continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The Fourier coefficient in one variable, as a continuous function
of the remaining variables. -/
def planeCoordinateFourierCoefficient (i : I) (n : ℤ) : B →ₗ[ℂ] B where
  toFun f := fourierCoeff (planeCoordinateCurried i f) n
  map_add' f g := by
    change fourierCoeff ((planeCoordinateCurried i f : T → B) + (planeCoordinateCurried i g : T → B)) n = _
    exact congrFun (fourierCoeff.add (planeCoordinateCurried_integrable i f)
      (planeCoordinateCurried_integrable i g)) n
  map_smul' c f := by
    change fourierCoeff (c • (planeCoordinateCurried i f : T → B)) n =
      c • fourierCoeff (planeCoordinateCurried i f) n
    exact fourierCoeff.const_smul _ _ _

/-- Evaluating a coefficient on the remaining coordinates commutes with
taking the Fourier coefficient in the designated variable. -/
theorem planeCoordinateFourierCoefficient_apply (i : I) (n : ℤ) (f : B) (x : I → Circle) :
    planeCoordinateFourierCoefficient i n f x =
      fourierCoeff (fun t : T ↦ f (update x i (toCircle t))) n := by
  change (fourierCoeff (planeCoordinateCurried i f) n) x = _
  rw [fourierCoeff, ContinuousMap.integral_apply
    ((planeCoordinateCurried_integrable i f).fourier_smul (-n)) x]
  rfl

/-- At a slice of a product coefficient, the vector-valued coefficient
agrees with the previously defined scalar coefficient. -/
theorem planeCoordinateFourierCoefficient_slice [Finite I] (i : I) (n : ℤ)
    (f : planeProductFunctions I) (x : I → Circle) :
    planeCoordinateFourierCoefficient i n f.val x =
      planeProjectiveFourierCoeff n (planeProductSlice x i f) := by
  rw [planeCoordinateFourierCoefficient_apply]
  rfl

variable [Fintype I]

/-- Extracting a coefficient from a product acts only on its indicated
one-plane factor. -/
theorem planeCoordinateFourierCoefficient_tensor (i : I) (n : ℤ)
    (f : I → ↥planeBasedEvenFunctions) (x : I → Circle) :
    planeCoordinateFourierCoefficient i n (planeProductTensor f).val x =
      (∏ j ∈ Finset.univ.erase i, (f j).val (x j)) * planeProjectiveFourierCoeff n (f i) := by
  let a := ∏ j ∈ Finset.univ.erase i, (f j).val (x j)
  rw [planeCoordinateFourierCoefficient_apply]
  have h : (fun t : T ↦ (planeProductTensor f).val (update x i (toCircle t))) =
      fun t ↦ a * planeCirclePullback (f i).val t := by
    funext t
    rw [planeProductTensor_apply, planeCirclePullback_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), update_self]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h, fourierCoeff.const_mul]
  rfl


private def planeCoordinateModeFunction (i : I) (m : ℤ) : B :=
  ⟨fun x ↦ (planeProjectiveMode m).val (x i), (planeProjectiveMode m).val.continuous.comp (continuous_apply i)⟩

private def planeCoordinateModeProjectorAux (i : I) (m : ℤ) : B →ₗ[ℂ] B :=
  (LinearMap.mulRight ℂ (planeCoordinateModeFunction i m)).comp
    (planeCoordinateFourierCoefficient i (2 * m))

private theorem planeCoordinateModeProjectorAux_apply (i : I) (m : ℤ) (f : B) (x : I → Circle) :
    planeCoordinateModeProjectorAux i m f x =
      planeCoordinateFourierCoefficient i (2 * m) f x * (planeProjectiveMode m).val (x i) := rfl

/-- Projection onto the mode of index $m$ in the $i$th variable,
using the nonconstant Fourier coefficient of frequency $2m$. -/
def planeCoordinateModeProjector (i : I) (m : ℤ) : Module.End ℂ (planeProductFunctions I) :=
  ((planeCoordinateModeProjectorAux i m).comp (planeProductFunctions I).subtype).codRestrict
    (planeProductFunctions I) (fun f ↦ by
      constructor
      · intro x j
        change planeCoordinateModeProjectorAux i m f.val (update x j (-x j)) =
          planeCoordinateModeProjectorAux i m f.val x
        rw [planeCoordinateModeProjectorAux_apply, planeCoordinateModeProjectorAux_apply]
        by_cases h : j = i
        · subst j
          simp only [update_self, (planeProjectiveMode m).property.2]
          congr 1
          simp only [planeCoordinateFourierCoefficient_apply, update_idem]
        · simp only [update_of_ne (Ne.symm h)]
          congr 1
          rw [planeCoordinateFourierCoefficient_apply, planeCoordinateFourierCoefficient_apply]
          congr 1
          funext t
          rw [update_comm h]
          have he := f.property.1 (update x i (toCircle t)) j
          simpa only [update_of_ne h] using he
      · intro x j hx
        change planeCoordinateModeProjectorAux i m f.val x = 0
        rw [planeCoordinateModeProjectorAux_apply]
        by_cases h : j = i
        · subst j
          rw [hx, (planeProjectiveMode m).property.1, mul_zero]
        · rw [planeCoordinateFourierCoefficient_apply]
          have hz : (fun t : T ↦ f.val (update x i (toCircle t))) = 0 := by
            funext t
            exact f.property.2 _ j (by rwa [update_of_ne h])
          rw [hz, fourierCoeff]
          simp)

@[simp] theorem planeCoordinateModeProjector_apply (i : I) (m : ℤ)
    (f : planeProductFunctions I) (x : I → Circle) :
    (planeCoordinateModeProjector i m f).val x =
      planeCoordinateFourierCoefficient i (2 * m) f.val x * (planeProjectiveMode m).val (x i) := rfl

/-- The coefficient projection on a product replaces just its specified
factor by the corresponding Fourier mode. -/
theorem planeCoordinateModeProjector_tensor (i : I) (m : ℤ) (f : I → ↥planeBasedEvenFunctions) :
    planeCoordinateModeProjector i m (planeProductTensor f) =
      planeProductTensor (update f i (planeProjectiveFourierCoeff (2 * m) (f i) • planeProjectiveMode m)) := by
  apply Subtype.ext
  ext x
  rw [planeCoordinateModeProjector_apply, planeCoordinateFourierCoefficient_tensor, planeProductTensor_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), update_self]
  have hg : (∏ j ∈ Finset.univ.erase i,
      (update f i (planeProjectiveFourierCoeff (2 * m) (f i) • planeProjectiveMode m) j).val (x j)) =
        ∏ j ∈ Finset.univ.erase i, (f j).val (x j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hg]
  change _ = (planeProjectiveFourierCoeff (2 * m) (f i) * (planeProjectiveMode m).val (x i)) * _
  ring

/-- A coordinate projection fixes the joint mode with the same index
in that coordinate and annihilates all modes with a different index. -/
theorem planeCoordinateModeProjector_mode (i : I) (m : ℤ) (hm : m ≠ 0) (a : I → ℤ) :
    planeCoordinateModeProjector i m (planeProductMode a) =
      if a i = m then planeProductMode a else 0 := by
  unfold planeProductMode
  rw [planeCoordinateModeProjector_tensor, planeProjectiveFourierCoeff_mode _ _ (mul_ne_zero (by decide) hm)]
  by_cases h : a i = m
  · subst m
    simp only [Pi.single_eq_same, one_smul, if_true]
    exact congrArg planeProductTensor (update_eq_self i _)
  · have h' : (2 * m : ℤ) ≠ 2 * a i := by omega
    rw [Pi.single_eq_of_ne h', zero_smul, if_neg h]
    exact planeProductTensor.map_coord_zero i (update_self i 0 _)



private def selectPlaneProductMode (a : I → ℤ) (s : List I) :
    Module.End ℂ (planeProductFunctions I) :=
  s.foldr (fun i L ↦ (planeCoordinateModeProjector i (a i)).comp L) LinearMap.id

private theorem selectPlaneProductMode_apply (a : I → ℤ) (ha : ∀ i, a i ≠ 0)
    (s : List I) (m : I → ℤ) :
    selectPlaneProductMode a s (planeProductMode m) =
      if ∀ i ∈ s, m i = a i then planeProductMode m else 0 := by
  classical
  induction s with
  | nil => simp [selectPlaneProductMode]
  | cons i s ih =>
    change planeCoordinateModeProjector i (a i) (selectPlaneProductMode a s (planeProductMode m)) = _
    rw [ih]
    by_cases h : ∀ j ∈ s, m j = a j
    · rw [if_pos h, planeCoordinateModeProjector_mode i (a i) (ha i) m]
      congr 1
      simp [h]
      exact fun _ ↦ h
    · simp [h, List.forall_mem_cons]

private theorem planeProjectiveMode_nonzero_at {m : ℤ} (hm : m ≠ 0) :
    ∃ x : Circle, (planeProjectiveMode m).val x ≠ 0 := by
  classical
  by_contra! h
  apply (planeProjectiveMode_linearIndependent.ne_zero ⟨m, hm⟩)
  apply Subtype.ext
  ext x
  exact h x

/-- The joint Laurent modes with nonzero index in every plane are
linearly independent. -/
theorem planeProductMode_linearIndependent :
    LinearIndependent ℂ (fun a : {a : I → ℤ // ∀ i, a i ≠ 0} ↦ planeProductMode a.val) := by
  classical
  let J := {a : I → ℤ // ∀ i, a i ≠ 0}
  have h (a : J) (i : I) : ∃ x, (planeProjectiveMode (a.val i)).val x ≠ 0 :=
    planeProjectiveMode_nonzero_at (a.property i)
  choose x hx using h
  have hvalue (a : J) : (planeProductMode a.val).val (x a) ≠ 0 := by
    rw [planeProductMode, planeProductTensor_apply]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hx a i)
  let F := LinearMap.pi (fun a : J ↦ ((planeProductMode a.val).val (x a))⁻¹ •
    ((ContinuousMap.evalCLM ℂ (x a)).toLinearMap.comp
      ((planeProductFunctions I).subtype.comp (selectPlaneProductMode a.val Finset.univ.toList))))
  apply LinearIndependent.of_comp F
  have heq : (⇑F ∘ fun a : J ↦ planeProductMode a.val) = fun a : J ↦ Pi.single a (1 : ℂ) := by
    funext m a
    change ((planeProductMode a.val).val (x a))⁻¹ *
      (selectPlaneProductMode a.val Finset.univ.toList (planeProductMode m.val)).val (x a) = _
    rw [selectPlaneProductMode_apply a.val a.property]
    by_cases h : m = a
    · subst m
      rw [if_pos (fun i _ ↦ rfl), inv_mul_cancel₀ (hvalue a), Pi.single_eq_same]
    · have hne : ¬ ∀ i ∈ Finset.univ.toList, m.val i = a.val i := by
        intro hm
        apply h
        apply Subtype.ext
        funext i
        exact hm i (by simp)
      rw [if_neg hne, Pi.single_eq_of_ne (Ne.symm h)]
      exact mul_zero _
  rw [heq]
  exact Pi.linearIndependent_single_one J ℂ



/-- In a specified variable a product coefficient is proportional to
the chosen Laurent mode with all the other variables fixed. -/
def HasPlaneCoordinateFactor (i : I) (m : ℤ) (f : planeProductFunctions I) : Prop :=
  ∀ (x : I → Circle) (u : Circle),
    f.val (update x i u) * (planeProjectiveMode m).val (x i) =
      f.val x * (planeProjectiveMode m).val u

/-- The Fourier projection imposes the corresponding factor in its own
variable. -/
theorem planeCoordinateModeProjector_hasFactor (i : I) (m : ℤ)
    (f : planeProductFunctions I) :
    HasPlaneCoordinateFactor i m (planeCoordinateModeProjector i m f) := by
  intro x u
  rw [planeCoordinateModeProjector_apply, planeCoordinateModeProjector_apply, update_self]
  have h : planeCoordinateFourierCoefficient i (2 * m) f.val (update x i u) =
      planeCoordinateFourierCoefficient i (2 * m) f.val x := by
    simp only [planeCoordinateFourierCoefficient_apply, update_idem]
  rw [h]
  ring

/-- Taking the Fourier projection in a different variable preserves an
already specified Laurent factor. -/
theorem HasPlaneCoordinateFactor.coordinateModeProjector {i j : I} (hij : i ≠ j)
    {m : ℤ} (k : ℤ) {f : planeProductFunctions I} (hf : HasPlaneCoordinateFactor i m f) :
    HasPlaneCoordinateFactor i m (planeCoordinateModeProjector j k f) := by
  intro x u
  rw [planeCoordinateModeProjector_apply, planeCoordinateModeProjector_apply, update_of_ne (Ne.symm hij)]
  let φ := (planeProjectiveMode m).val
  let ψ := (planeProjectiveMode k).val
  let F := planeCoordinateFourierCoefficient j (2 * k) f.val
  have h : F (update x i u) * φ (x i) = F x * φ u := by
    dsimp only [F]
    rw [planeCoordinateFourierCoefficient_apply, planeCoordinateFourierCoefficient_apply,
      mul_comm _ (φ (x i)), mul_comm _ (φ u),
      ← fourierCoeff.const_mul, ← fourierCoeff.const_mul]
    congr 1
    funext t
    rw [update_comm hij]
    have ht := hf (update x j (toCircle t)) u
    rw [update_of_ne hij] at ht
    exact (mul_comm _ _).trans (ht.trans (mul_comm _ _))
  change (F (update x i u) * ψ (x j)) * φ (x i) = (F x * ψ (x j)) * φ u
  calc
    _ = (F (update x i u) * φ (x i)) * ψ (x j) := by ring
    _ = (F x * φ u) * ψ (x j) := congrArg (· * ψ (x j)) h
    _ = _ := by ring



/-- If every variable has its prescribed nonzero Laurent factor, the
entire coefficient is a scalar multiple of the joint mode. -/
theorem eq_smul_planeProductMode_of_factors {m : I → ℤ} (hm : ∀ i, m i ≠ 0)
    {f : planeProductFunctions I} (hf : ∀ i, HasPlaneCoordinateFactor i (m i) f) :
    ∃ c : ℂ, f = c • planeProductMode m := by
  classical
  choose z hz using (fun i ↦ planeProjectiveMode_nonzero_at (hm i))
  let φ : I → C(Circle, ℂ) := fun i ↦ (planeProjectiveMode (m i)).val
  have hz' : (∏ i, φ i (z i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hz i)
  refine ⟨f.val z / (∏ i, φ i (z i)), ?_⟩
  apply Subtype.ext
  ext x
  let y (s : Finset I) (i : I) := if i ∈ s then x i else z i
  have he (s : Finset I) :
      f.val (y s) * (∏ i ∈ s, φ i (z i)) = f.val z * (∏ i ∈ s, φ i (x i)) := by
    induction s using Finset.induction_on with
    | empty => simp [y]
    | insert i s hi ih =>
      have hy : y (insert i s) = update (y s) i (x i) := by
        funext j
        by_cases h : j = i
        · subst j
          simp [y]
        · simp [y, h, update_of_ne h]
      have hu : y s i = z i := if_neg hi
      have h := hf i (y s) (x i)
      change f.val (update (y s) i (x i)) * φ i (y s i) = f.val (y s) * φ i (x i) at h
      rw [hu] at h
      rw [hy, Finset.prod_insert hi, Finset.prod_insert hi, ← mul_assoc, h]
      calc
        _ = (f.val (y s) * ∏ j ∈ s, φ j (z j)) * φ i (x i) := by ring
        _ = (f.val z * ∏ j ∈ s, φ j (x j)) * φ i (x i) := congrArg (· * φ i (x i)) ih
        _ = _ := by ring
  have huniv : y Finset.univ = x := funext fun i ↦ by simp [y]
  have hfval := he Finset.univ
  rw [huniv] at hfval
  change f.val x = (f.val z / (∏ i, φ i (z i))) * (planeProductMode m).val x
  rw [planeProductMode, planeProductTensor_apply]
  change f.val x = (f.val z / (∏ i, φ i (z i))) * ∏ i, φ i (x i)
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff hz').2 hfval


end ClassicalFPP.SectionFour.RealPlane

