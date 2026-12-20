import ClassicalFPP.SectionFourLemma47PlaneReflection
import ClassicalFPP.SectionFourPlaneDiscreteSeriesCompactGeneration
import ClassicalFPP.SectionFourPlaneDiscreteSeriesCompactDifferential

/-! Separation of the reflected lowest circle characters in the original
orthogonal plane. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups Representation SemidirectProduct
open scoped Matrix

namespace ClassicalFPP.SectionFour.RealPlane

local notation "O₂" => planeOriginalPlaneCompact
local notation "D" => lemma47PlaneRotations
local notation "F" => lemma47PlaneReflections
local notation "r" => planeOriginalPlaneReflection

/-- A rotation regarded as an element of the determinant-one subgroup. -/
def lemma47Rotation (t : ℝ) : D :=
  ⟨planeDiscreteCircleRotation t,
    (typeASpecialOrthogonalToDeterminantKernel (J := Fin 2)
      ⟨(sl2Rotation t).val, Matrix.mem_specialOrthogonalGroup_iff.mpr
        ⟨sl2Rotation_mem_orthogonalGroup t, (sl2Rotation t).property⟩⟩).property⟩

private theorem rotation_surjective (d : D) : ∃ t, lemma47Rotation t = d := by
  have hdet : d.val.val.val.det = 1 := congrArg Units.val d.property
  obtain ⟨t, ht⟩ := planeDiscreteCircleRotation_surjective d.val hdet
  exact ⟨t, Subtype.ext ht⟩

private theorem rotation_realMatrix (t : ℝ) :
    (lemma47Rotation t).val.val.val = (sl2Rotation t).val := rfl

private theorem rotation_add (s t : ℝ) :
    lemma47Rotation (s + t) = lemma47Rotation s * lemma47Rotation t := by
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  change (lemma47Rotation (s + t)).val.val.val =
    (lemma47Rotation s).val.val.val * (lemma47Rotation t).val.val.val
  rw [rotation_realMatrix, rotation_realMatrix, rotation_realMatrix, sl2Rotation_add]
  rfl

private theorem rotation_zero : lemma47Rotation 0 = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  change (lemma47Rotation 0).val.val.val = 1
  rw [rotation_realMatrix, sl2Rotation_zero]
  rfl

private def rotationEntry (d : D) : ℂ :=
  (d.val.val.val 0 0 : ℂ) + Complex.I * (d.val.val.val 0 1 : ℂ)

private theorem rotationEntry_apply (t : ℝ) :
    rotationEntry (lemma47Rotation t) = Complex.exp ((t : ℂ) * Complex.I) := by
  rw [rotationEntry, rotation_realMatrix, Complex.exp_mul_I]
  simp [sl2Rotation, mul_comm]

/-- The circle character of degree `k` in the original orthogonal plane. -/
def lemma47CircleCharacter (k : ℕ) : D →* ℂ where
  toFun d := rotationEntry d ^ k
  map_one' := by rw [← rotation_zero, rotationEntry_apply]; simp
  map_mul' x y := by
    obtain ⟨s, rfl⟩ := rotation_surjective x
    obtain ⟨t, rfl⟩ := rotation_surjective y
    rw [← rotation_add, rotationEntry_apply, rotationEntry_apply, rotationEntry_apply,
      Complex.ofReal_add, add_mul, Complex.exp_add, mul_pow]

@[simp] theorem lemma47CircleCharacter_rotation (k : ℕ) (t : ℝ) :
    lemma47CircleCharacter k (lemma47Rotation t) =
      Complex.exp ((k : ℂ) * Complex.I * (t : ℂ)) := by
  change rotationEntry (lemma47Rotation t) ^ k = _
  rw [rotationEntry_apply, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- The action of the reflection complement on the rotation subgroup. -/
def lemma47PlaneReflectionAction : F →* MulAut D :=
  (D).normalizerMonoidHom.comp
    (Subgroup.inclusion ((D).normalizer_eq_top ▸ le_top))

private def planeReflection : F := ⟨r, Or.inr rfl⟩

private theorem planeReflection_inv : planeReflection⁻¹ = planeReflection :=
  inv_eq_of_mul_eq_one_right (Subtype.ext planeOriginalPlaneReflection_square)

private theorem reflectionAction_rotation (t : ℝ) :
    lemma47PlaneReflectionAction planeReflection (lemma47Rotation t) = lemma47Rotation (-t) := by
  have hr : r⁻¹ = r := inv_eq_of_mul_eq_one_right planeOriginalPlaneReflection_square
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  change (r).val.val * (lemma47Rotation t).val.val.val * (r⁻¹ : O₂).val.val =
    (lemma47Rotation (-t)).val.val.val
  rw [hr, rotation_realMatrix, rotation_realMatrix, planeOriginalPlaneReflection_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Rotation, Real.cos_neg, Real.sin_neg]

/-- A positive circle degree is distinct from its conjugate under the
coordinate reflection. -/
theorem lemma47CircleCharacter_ne_reflection (k : ℕ) (hk : 0 < k) :
    reflectedCharacter lemma47PlaneReflectionAction (lemma47CircleCharacter k) 1 ≠
      reflectedCharacter lemma47PlaneReflectionAction (lemma47CircleCharacter k) planeReflection := by
  intro h
  let t : ℝ := Real.pi / (2 * (k : ℝ))
  have he := DFunLike.congr_fun h (lemma47Rotation t)
  change lemma47CircleCharacter k (lemma47PlaneReflectionAction (1 : F)⁻¹
    (lemma47Rotation t)) = lemma47CircleCharacter k
      (lemma47PlaneReflectionAction planeReflection⁻¹ (lemma47Rotation t)) at he
  rw [inv_one, map_one, MulAut.one_apply, planeReflection_inv,
    reflectionAction_rotation, lemma47CircleCharacter_rotation,
    lemma47CircleCharacter_rotation] at he
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have hp : (k : ℂ) * Complex.I * (t : ℂ) = (Real.pi : ℂ) / 2 * Complex.I := by
    dsimp [t]
    push_cast
    field_simp
  have hn : (k : ℂ) * Complex.I * ((-t : ℝ) : ℂ) =
      -(Real.pi : ℂ) / 2 * Complex.I := by
    rw [Complex.ofReal_neg, mul_neg, hp, neg_div, neg_mul]
  rw [hp, hn, Complex.exp_pi_div_two_mul_I, Complex.exp_neg_pi_div_two_mul_I] at he
  have hIm := congrArg Complex.im he
  norm_num at hIm

/-- Reflections in the original plane give distinct conjugates of every
positive-degree circle character. -/
theorem lemma47Plane_reflectedCharacter_injective (k : ℕ) (hk : 0 < k) :
    Function.Injective
      (reflectedCharacter lemma47PlaneReflectionAction (lemma47CircleCharacter k)) := by
  intro x y h
  have casesF (f : F) : f = 1 ∨ f = planeReflection := by
    rcases f.property with hf | hf
    · exact Or.inl (Subtype.ext hf)
    · exact Or.inr (Subtype.ext hf)
  rcases casesF x with rfl | rfl <;> rcases casesF y with rfl | rfl
  · rfl
  · exact (lemma47CircleCharacter_ne_reflection k hk h).elim
  · exact (lemma47CircleCharacter_ne_reflection k hk h.symm).elim
  · rfl

private theorem planeAction_coordinate (k : ℕ) (hk : 0 < k) (t : ℝ)
    (v : planeDiscreteCarrier) (i : Bool × ℕ) :
    planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t) v i =
      Complex.exp (planeDiscreteWeight k i.1 i.2 * Complex.I * (t : ℂ)) * v i := by
  let l : planeDiscreteCarrier →ₗ[ℂ] ℂ := Finsupp.lapply i
  let A := planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)
  let c := Complex.exp (planeDiscreteWeight k i.1 i.2 * Complex.I * (t : ℂ))
  change (l.comp A) v = (c • l) v
  congr 1
  apply Finsupp.lhom_ext
  rintro ⟨s, n⟩ z
  change l (A (Finsupp.single (s, n) z)) = c • l (Finsupp.single (s, n) z)
  rw [← Finsupp.smul_single_one (s, n) z]
  change l (A (z • planeDiscreteBasis s n)) = c • l (z • planeDiscreteBasis s n)
  rw [map_smul, map_smul, map_smul, planeDiscreteCompactAction_circle_exp, map_smul]
  change z • (Complex.exp (planeDiscreteWeight k s n * Complex.I * (t : ℂ)) •
    (planeDiscreteBasis s n) i) = c • (z • (planeDiscreteBasis s n) i)
  by_cases h : (s, n) = i
  · subst i
    simp [c, mul_left_comm]
  · simp [planeDiscreteBasis, Finsupp.single_eq_of_ne (Ne.symm h)]

/-- Each nonzero coordinate of a circle eigenvector has the corresponding
degree in the two discrete-series strings. -/
theorem lemma47Plane_circle_eigenweight (k : ℕ) (hk : 0 < k) (v : planeDiscreteCarrier)
    (a : ℂ)
    (hv : ∀ t : ℝ, planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t) v =
      Complex.exp (a * Complex.I * (t : ℂ)) • v)
    (i : Bool × ℕ) (hi : v i ≠ 0) :
    a = planeDiscreteWeight k i.1 i.2 := by
  have he (t : ℝ) : Complex.exp (a * Complex.I * (t : ℂ)) =
      Complex.exp (planeDiscreteWeight k i.1 i.2 * Complex.I * (t : ℂ)) := by
    apply mul_right_cancel₀ hi
    have h := congrArg (fun w : planeDiscreteCarrier ↦ w i) (hv t)
    rw [planeAction_coordinate] at h
    exact h.symm
  have deriv (c : ℂ) :
      HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) c 0 := by
    have hc : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    simpa using (hc.const_mul c).cexp
  apply mul_right_cancel₀ Complex.I_ne_zero
  exact (deriv (a * Complex.I)).unique ((funext he).symm ▸
    deriv (planeDiscreteWeight k i.1 i.2 * Complex.I))

/-- The lowest positive degree of the original discrete plane occurs
on precisely the line generated by the first positive basis vector. -/
theorem lemma47Plane_circle_characterSpace (k : ℕ) (hk : 0 < k) :
    compactCharacterSpace (planeDiscreteCompactAction k hk) (D).subtype
      (lemma47CircleCharacter k).toHomUnits =
      ℂ ∙ planeDiscreteBasis true 0 := by
  ext v
  rw [mem_compactCharacterSpace, Submodule.mem_span_singleton]
  constructor
  · intro hv
    refine ⟨v (true, 0), ?_⟩
    symm
    apply Finsupp.ext
    intro i
    by_cases hi : v i = 0
    · by_cases h : i = (true, 0)
      · subst i
        simp [hi]
      · simp [planeDiscreteBasis, Finsupp.single_eq_of_ne h, hi]
    · have hw := lemma47Plane_circle_eigenweight k hk v (k : ℂ) (fun t ↦ by
        have he := hv (lemma47Rotation t)
        change planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t) v =
          ((lemma47CircleCharacter k).toHomUnits (lemma47Rotation t) : ℂ) • v at he
        rwa [MonoidHom.coe_toHomUnits, lemma47CircleCharacter_rotation] at he) i hi
      have h0 : planeDiscreteWeight k true 0 = (k : ℂ) := by simp [planeDiscreteWeight]
      have h : i = (true, 0) := planeDiscreteWeight_injective k hk (hw.symm.trans h0.symm)
      subst i
      simp [planeDiscreteBasis]
  · rintro ⟨z, rfl⟩ d
    obtain ⟨t, rfl⟩ := rotation_surjective d
    change planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)
      (z • planeDiscreteBasis true 0) = _
    rw [map_smul, planeDiscreteCompactAction_circle_exp, MonoidHom.coe_toHomUnits,
      lemma47CircleCharacter_rotation]
    simp [planeDiscreteWeight, smul_comm z]

end ClassicalFPP.SectionFour.RealPlane
