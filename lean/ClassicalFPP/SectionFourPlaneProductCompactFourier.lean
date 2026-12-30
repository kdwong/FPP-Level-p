import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourPlaneProductAction
import ClassicalFPP.SectionFourPlaneProductFourier
import ClassicalFPP.SectionFourPlaneFourierSpan
import ClassicalFPP.SectionFourPlaneProjectiveOrthogonal
import ClassicalFPP.SectionFourPlaneDiscreteSeriesCompactGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothFiniteCoinduction

/-! Uniform finiteness of the Fourier support of a compact-finite
coefficient in each of its circle variables. -/

noncomputable section

open Function AddCircle Langlands.RealCoveringGroups
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "G" => Matrix.GeneralLinearGroup (Fin 2) ℝ
local notation "K" => planeOriginalPlaneCompact
local notation "T" => AddCircle (1 : ℝ)

private local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private def planeRotationCompact (z : Circle) : K :=
  ⟨planeMatrixRotation z, by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [← neg_neg t, ← planeDiscreteCircleRotation_eq_planeMatrixRotation]
    exact (planeDiscreteCircleRotation (-t)).property⟩

/-- The restriction of the product representation to the actual
orthogonal group on every plane. -/
def planeProductCompactAction : Representation ℂ (I → K) (planeProductFunctions I) :=
  planeProductAction.comp
    { toFun g i := (g i).val
      map_one' := rfl
      map_mul' _ _ := rfl }

private def planeCoordinateRotation (i : I) (t : T) : I → K :=
  Pi.mulSingle i (planeRotationCompact (toCircle t))

@[simp] private theorem planeProductCompactAction_rotation (i : I) (t : T) :
    planeProductCompactAction (planeCoordinateRotation i t) =
      planeCoordinateAction i (planeMatrixRotation (toCircle t)) := by
  have he : (fun j ↦ (planeCoordinateRotation i t j).val) =
      Pi.mulSingle i (planeMatrixRotation (toCircle t)) := by
    funext j
    by_cases h : j = i
    · subst j
      simp only [planeCoordinateRotation, Pi.mulSingle_eq_same, planeRotationCompact]
    · simp only [planeCoordinateRotation, Pi.mulSingle_eq_of_ne h]
      rfl
  change planeProductAction (fun j ↦ (planeCoordinateRotation i t j).val) = _
  rw [he, planeProductAction_mulSingle]

/-- A compact-finite vector has a finite set of Fourier frequencies in
each variable, uniformly in the values of all remaining variables. -/
theorem finite_support_planeProductFourier_coefficient
    (W : Subrepresentation (planeProductCompactAction (I := I))) [Module.Finite ℂ W.toSubmodule]
    (f : W.toSubmodule) (i : I) :
    {n : ℤ | ∃ x : I → Circle, planeCoordinateFourierCoefficient i n f.val.val x ≠ 0}.Finite := by
  let Z := {n : ℤ | n ≠ 0 ∧ ∃ x : I → Circle, planeCoordinateFourierCoefficient i n f.val.val x ≠ 0}
  have hZ : Z.Finite := finite_of_fourier_dual_orbit
      (fun t ↦ W.toRepresentation (planeCoordinateRotation i t) f) Z (by
        intro n hn
        obtain ⟨x, hx⟩ := hn.2
        let c := planeCoordinateFourierCoefficient i n f.val.val x
        let φ := (planeProjectiveFourierCoeff n).comp
          ((planeProductSlice x i).toLinearMap.comp W.toSubmodule.subtype)
        refine ⟨c⁻¹ • φ, fun t ↦ ?_⟩
        change c⁻¹ * planeProjectiveFourierCoeff n
          (planeProductSlice x i (planeProductCompactAction (planeCoordinateRotation i t) f.val)) =
          fourier (-n) t
        rw [planeProductCompactAction_rotation]
        change c⁻¹ * planeProjectiveFourierCoeff n
          (planeProductSlice x i (planeCoordinateOperator i (planeMatrixRotation (toCircle t)) f.val)) = _
        rw [planeProductSlice_coordinateOperator]
        change c⁻¹ * fourierCoeff (planeCirclePullback
          (planeProjectiveFunctionRepresentation (planeMatrixRotation (toCircle t))
            (planeProductSlice x i f.val)).val) n = _
        rw [fourierCoeff_planeProjective_rotation _ _ _ hn.1]
        change c⁻¹ * (fourier (-n) t * planeProjectiveFourierCoeff n
          (planeProductSlice x i f.val)) = _
        rw [← planeCoordinateFourierCoefficient_slice i n f.val x]
        change c⁻¹ * (fourier (-n) t * c) = _
        rw [mul_comm (fourier (-n) t), ← mul_assoc, inv_mul_cancel₀ hx, one_mul])
  refine (hZ.union (Set.finite_singleton 0)).subset ?_
  intro n hn
  by_cases h : n = 0
  · exact Or.inr h
  · exact Or.inl ⟨h, hn⟩


/-- A compact-finite product coefficient is the sum of its finitely many
Fourier projections in any fixed variable. -/
theorem planeProduct_compactFinite_eq_sum_coordinateModes
    (W : Subrepresentation (planeProductCompactAction (I := I))) [Module.Finite ℂ W.toSubmodule]
    (f : W.toSubmodule) (i : I) :
    ∃ s : Finset ℤ, f.val = ∑ n ∈ s, planeCoordinateModeProjector i (n / 2) f.val := by
  classical
  have hs := finite_support_planeProductFourier_coefficient W f i
  let s := hs.toFinset.filter Even
  refine ⟨s, ?_⟩
  apply Subtype.ext
  ext x
  have hsx (n : ℤ) (hn : n ∉ s) :
      planeProjectiveFourierCoeff n (planeProductSlice x i f.val) = 0 := by
    by_cases he : Even n
    · by_contra h
      apply hn
      exact Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr ⟨x, by
        rwa [planeCoordinateFourierCoefficient_slice]⟩, he⟩
    · exact planeProjectiveFourierCoeff_eq_zero_of_odd _ _ (Int.not_even_iff_odd.mp he)
  have hslice := congrArg (fun v : planeBasedEvenFunctions ↦ v.val (x i))
    (planeProjective_eq_sum_of_fourier_support (planeProductSlice x i f.val) s hsx)
  rw [planeProductSlice_apply, update_eq_self] at hslice
  change f.val.val x = (ContinuousMap.evalCLM ℂ x)
    ((planeProductFunctions I).subtype (∑ n ∈ s, planeCoordinateModeProjector i (n / 2) f.val))
  rw [map_sum, map_sum, hslice]
  change (ContinuousMap.evalCLM ℂ (x i))
    (planeBasedEvenFunctions.subtype
      (∑ n ∈ s, planeProjectiveFourierCoeff n (planeProductSlice x i f.val) • planeProjectiveMode (n / 2))) = _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hh : 2 * (n / 2) = n := by
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hn).2
    omega
  simp only [map_smul, ContinuousMap.evalCLM_apply, Submodule.subtype_apply,
    planeCoordinateModeProjector_apply, hh, planeCoordinateFourierCoefficient_slice, smul_eq_mul]



private theorem planeCompactAction_mode (k : K) (m : ℤ) :
    ∃ c : ℂ, ∃ b : Bool,
      planeProjectiveFunctionRepresentation k.val (planeProjectiveMode m) =
        c • planeProjectiveMode (if b then m else -m) := by
  obtain ⟨t, rfl | rfl⟩ := planeDiscreteCircleRotation_or_reflection k
  · refine ⟨(Circle.exp (-t) : ℂ) ^ (-(2 * m)), true, ?_⟩
    rw [if_pos rfl, planeDiscreteCircleRotation_eq_planeMatrixRotation, planeProjectiveMode_rotation]
  · refine ⟨(Circle.exp (-t) : ℂ) ^ (-(2 * m)), false, ?_⟩
    change planeProjectiveFunctionRepresentation
      (planeOriginalPlaneReflection.val * (planeDiscreteCircleRotation t).val) (planeProjectiveMode m) =
        _ • planeProjectiveMode (-m)
    rw [map_mul, Module.End.mul_apply, planeDiscreteCircleRotation_eq_planeMatrixRotation,
      planeProjectiveMode_rotation, map_smul, planeOriginalPlaneReflection_eq_planeMatrixReflection,
      planeProjectiveMode_reflection]

/-- Every joint mode is compact-finite. Its compact translates are
contained in the finite span obtained by independently changing the
sign of each index. -/
theorem planeProductModeSpan_le_compactFinite :
    planeProductModeSpan (I := I) ≤ (kFiniteVectors planeProductCompactAction).toSubmodule := by
  apply Submodule.span_le.mpr
  rintro _ ⟨m, rfl⟩
  let flip (b : I → Bool) (i : I) := if b i then m i else -m i
  let S := Set.range (fun b : I → Bool ↦ planeProductMode (flip b))
  let U := Submodule.span ℂ S
  have hU (k : I → K) : U ≤ U.comap (planeProductCompactAction k) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    change planeProductAction (fun i ↦ (k i).val)
      (planeProductTensor (fun i ↦ planeProjectiveMode (flip b i))) ∈ U
    rw [planeProductAction_tensor]
    choose c t ht using (fun i ↦ planeCompactAction_mode (k i) (flip b i))
    rw [show (fun i ↦ planeProjectiveFunctionRepresentation (k i).val
      (planeProjectiveMode (flip b i))) =
        (fun i ↦ c i • planeProjectiveMode (if t i then flip b i else -flip b i)) from funext ht,
      ContinuousMultilinearMap.map_smul_univ]
    let b' : I → Bool := fun i ↦ if t i then b i else !(b i)
    have hflip : (fun i ↦ if t i then flip b i else -flip b i) = flip b' := by
      funext i
      cases ht' : t i <;> cases hb : b i <;> simp [b', flip, ht', hb]
    have hmode : (planeProductTensor (fun i ↦ planeProjectiveMode
        (if t i then flip b i else -flip b i))) ∈ U := by
      apply Submodule.subset_span
      exact ⟨b', congrArg planeProductMode hflip.symm⟩
    exact U.smul_mem _ hmode
  let W : Subrepresentation planeProductCompactAction := ⟨U, fun k _ h ↦ hU k h⟩
  have hfin : Module.Finite ℂ U := Module.Finite.span_of_finite ℂ (Set.finite_range _)
  have hm : planeProductMode m ∈ U :=
    Submodule.subset_span ⟨fun _ ↦ true, congrArg planeProductMode (funext fun i ↦ by simp [flip])⟩
  exact ⟨W, hm, hfin⟩



private theorem planeCoordinateModeProjector_zero (i : I) : planeCoordinateModeProjector i 0 = 0 := by
  ext f : 1
  apply Subtype.ext
  ext x
  simp [planeCoordinateModeProjector_apply, planeProjectiveMode_apply]

private theorem list_planeCoordinateProjectors_hasFactor (s : List I) (hs : s.Nodup)
    (a : I → ℤ) (f : planeProductFunctions I) (i : I) (hi : i ∈ s) :
    HasPlaneCoordinateFactor i (a i)
      ((s.map (fun j ↦ planeCoordinateModeProjector j (a j))).prod f) := by
  induction s with
  | nil => simp at hi
  | cons j s ih =>
    change HasPlaneCoordinateFactor i (a i)
      (planeCoordinateModeProjector j (a j) ((s.map (fun k ↦ planeCoordinateModeProjector k (a k))).prod f))
    obtain ⟨hj, hns⟩ := List.nodup_cons.mp hs
    rcases List.mem_cons.mp hi with rfl | htail
    · exact planeCoordinateModeProjector_hasFactor _ _ _
    · refine (ih hns htail).coordinateModeProjector ?_ _
      rintro rfl
      exact hj htail

private theorem list_planeCoordinateProjectors_mem_span (s : List I) (hs : s.Nodup)
    (hs' : ∀ i, i ∈ s) (a : I → ℤ) (f : planeProductFunctions I) :
    (s.map (fun j ↦ planeCoordinateModeProjector j (a j))).prod f ∈ planeProductModeSpan := by
  by_cases h : ∀ i, a i ≠ 0
  · obtain ⟨c, hc⟩ := eq_smul_planeProductMode_of_factors h
      (fun i ↦ list_planeCoordinateProjectors_hasFactor s hs a f i (hs' i))
    rw [hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hz : (0 : Module.End ℂ (planeProductFunctions I)) ∈
        s.map (fun j ↦ planeCoordinateModeProjector j (a j)) :=
      List.mem_map.mpr ⟨i, hs' i, hi ▸ planeCoordinateModeProjector_zero i⟩
    rw [List.prod_eq_zero hz, LinearMap.zero_apply]
    exact Submodule.zero_mem _

private theorem list_end_prod_fixes (f : planeProductFunctions I)
    (s : List (Module.End ℂ (planeProductFunctions I))) (h : ∀ a ∈ s, a f = f) : s.prod f = f := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.prod_cons, Module.End.mul_apply, ih (fun j hj ↦ h j (List.mem_cons_of_mem _ hj))]
    exact h a List.mem_cons_self

/-- The compact-finite part of the product realization is exactly the
algebraic space of joint Laurent modes. -/
theorem planeProductCompactFinite_eq_span :
    (kFiniteVectors (planeProductCompactAction (I := I))).toSubmodule = planeProductModeSpan := by
  classical
  apply le_antisymm
  · rintro f ⟨W, hf, hW⟩
    let : Module.Finite ℂ W.toSubmodule := hW
    let w : W.toSubmodule := ⟨f, hf⟩
    choose S hS using (fun i ↦ planeProduct_compactFinite_eq_sum_coordinateModes W w i)
    let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
    let A := MultilinearMap.mkPiAlgebraFin ℂ (Fintype.card I) (Module.End ℂ (planeProductFunctions I))
    let Q (i : Fin (Fintype.card I)) := ∑ n ∈ S (e i), planeCoordinateModeProjector (e i) (n / 2)
    have hfix : A Q f = f := by
      change (List.ofFn Q).prod f = f
      apply list_end_prod_fixes
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      change (∑ n ∈ S (e i), planeCoordinateModeProjector (e i) (n / 2)) f = f
      rw [LinearMap.sum_apply]
      exact (hS (e i)).symm
    have heq : A Q = ∑ r ∈ Fintype.piFinset (fun i ↦ S (e i)),
        A (fun i ↦ planeCoordinateModeProjector (e i) (r i / 2)) :=
      A.map_sum_finset _ _
    rw [← hfix, heq, LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro r hr
    let a (i : I) := r (e.symm i) / 2
    let s := List.ofFn e
    have hlist : List.ofFn (fun i ↦ planeCoordinateModeProjector (e i) (r i / 2)) =
        s.map (fun i ↦ planeCoordinateModeProjector i (a i)) := by
      rw [show s = List.ofFn e from rfl, List.map_ofFn]
      apply congrArg List.ofFn
      funext i
      simp [a]
    change (List.ofFn (fun i ↦ planeCoordinateModeProjector (e i) (r i / 2))).prod f ∈ planeProductModeSpan
    rw [hlist]
    exact list_planeCoordinateProjectors_mem_span s (List.nodup_ofFn.mpr e.injective)
      (fun i ↦ List.mem_ofFn.mpr ⟨e.symm i, e.apply_symm_apply i⟩) a f
  · exact planeProductModeSpan_le_compactFinite


end ClassicalFPP.SectionFour.RealPlane

