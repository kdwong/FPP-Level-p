import ClassicalFPP.SectionFourPlaneProjectiveCompactFinite
import ClassicalFPP.SectionFourPlaneDiscreteSeriesOrthogonalSum
import Mathlib.Algebra.Module.Submodule.Equiv

/-! Identification of the projective line's compact-finite coefficient
with the carrier of the two weight strings of degree two. -/

noncomputable section

open Langlands.RealCoveringGroups
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

local notation "V" => planeBasedEvenFunctions
local notation "W" => (kFiniteVectors planeProjectiveCompactAction).toSubmodule

/-- The positive and negative weight strings of lowest weight two
correspond to the positive and negative nonzero Laurent indices. -/
def planeProjectiveStringIndex (s : Bool) (n : ℕ) : ℤ :=
  if s then (n : ℤ) + 1 else -((n : ℤ) + 1)

private def stringIndex (j : Bool × ℕ) : {m : ℤ // m ≠ 0} :=
  ⟨planeProjectiveStringIndex j.1 j.2, by
    rcases j with ⟨s, n⟩
    cases s <;> simp [planeProjectiveStringIndex] <;> omega⟩

private theorem stringIndex_injective : Function.Injective stringIndex := by
  rintro ⟨s, n⟩ ⟨t, k⟩ h
  have he := congrArg Subtype.val h
  change planeProjectiveStringIndex s n = planeProjectiveStringIndex t k at he
  cases s <;> cases t <;> simp [planeProjectiveStringIndex] at he ⊢ <;> omega

private theorem stringIndex_surjective : Function.Surjective stringIndex := by
  rintro ⟨m, hm⟩
  by_cases h : 0 < m
  · refine ⟨(true, (m - 1).toNat), Subtype.ext ?_⟩
    change ((m - 1).toNat : ℤ) + 1 = m
    omega
  · refine ⟨(false, (-m - 1).toNat), Subtype.ext ?_⟩
    change -(((-m - 1).toNat : ℤ) + 1) = m
    omega

/-- The two strings enumerate precisely the nonzero Laurent indices. -/
def planeProjectiveStringIndices : (Bool × ℕ) ≃ {m : ℤ // m ≠ 0} :=
  Equiv.ofBijective stringIndex ⟨stringIndex_injective, stringIndex_surjective⟩

@[simp] theorem planeProjectiveStringIndices_val (u : Bool × ℕ) :
    (planeProjectiveStringIndices u).val = planeProjectiveStringIndex u.1 u.2 :=
  rfl


/-- The based Laurent vector with the normalization of the two-string
raising operators. -/
def planeProjectiveStringVector (s : Bool) (n : ℕ) : V :=
  (n.factorial : ℂ) • planeProjectiveMode (planeProjectiveStringIndex s n)

private theorem stringVector_independent :
    LinearIndependent ℂ (fun j : Bool × ℕ ↦ planeProjectiveStringVector j.1 j.2) := by
  have h := planeProjectiveMode_linearIndependent.comp stringIndex stringIndex_injective
  let c (j : Bool × ℕ) : ℂˣ :=
    Units.mk0 (j.2.factorial : ℂ) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  change LinearIndependent ℂ (fun j : Bool × ℕ ↦
    (c j : ℂ) • planeProjectiveMode (stringIndex j).val)
  exact h.units_smul c

private theorem stringVector_span :
    Submodule.span ℂ (Set.range (fun j : Bool × ℕ ↦ planeProjectiveStringVector j.1 j.2)) = W := by
  rw [planeProjectiveCompactFinite_eq_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨s, n⟩, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨m, rfl⟩
    by_cases hm : m = 0
    · subst m
      have hz : planeProjectiveMode 0 = 0 := by
        apply Subtype.ext
        ext u
        simp [planeProjectiveMode_apply]
      exact hz ▸ (Submodule.zero_mem _)
    · obtain ⟨⟨s, n⟩, h⟩ := stringIndex_surjective ⟨m, hm⟩
      have hj : planeProjectiveStringIndex s n = m := congrArg Subtype.val h
      have hv := Submodule.smul_mem
        (Submodule.span ℂ (Set.range (fun j : Bool × ℕ ↦ planeProjectiveStringVector j.1 j.2)))
        ((n.factorial : ℂ)⁻¹) (Submodule.subset_span ⟨(s,n), rfl⟩)
      have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      change planeProjectiveMode m ∈
        Submodule.span ℂ (Set.range (fun j : Bool × ℕ ↦ planeProjectiveStringVector j.1 j.2))
      simpa only [planeProjectiveStringVector, hj, smul_smul, inv_mul_cancel₀ hn, one_smul] using hv

/-- The factorial-normalized modes identify the two-string carrier
with the compact-finite projective-line coefficient. -/
def planeProjectiveStringEquiv : planeDiscreteCarrier ≃ₗ[ℂ] W :=
  stringVector_independent.linearCombinationEquiv.trans (LinearEquiv.ofEq _ _ stringVector_span)

@[simp] theorem planeProjectiveStringEquiv_basis (s : Bool) (n : ℕ) :
    (planeProjectiveStringEquiv (planeDiscreteBasis s n)).val = planeProjectiveStringVector s n := by
  change Finsupp.linearCombination ℂ (fun j : Bool × ℕ ↦ planeProjectiveStringVector j.1 j.2)
    (Finsupp.single (s,n) 1) = _
  rw [Finsupp.linearCombination_single, one_smul]


private theorem stringIndex_reflection (s : Bool) (n : ℕ) :
    -planeProjectiveStringIndex s n = planeProjectiveStringIndex (!s) n := by
  cases s <;> simp [planeProjectiveStringIndex]

private theorem planeProjectiveStringVector_reflection (s : Bool) (n : ℕ) :
    planeProjectiveFunctionRepresentation planeMatrixReflection (planeProjectiveStringVector s n) =
      planeProjectiveStringVector (!s) n := by
  simp only [planeProjectiveStringVector, map_smul, planeProjectiveMode_reflection,
    stringIndex_reflection]

private theorem stringIndex_rotation (s : Bool) (n : ℕ) (t : ℝ) :
    (Circle.exp (-t) : ℂ) ^ (-(2 * planeProjectiveStringIndex s n)) =
      (if s then (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)
        else (Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) ^ (2 + 2 * n) := by
  cases s
  · have h : -(2 * planeProjectiveStringIndex false n) = ((2 + 2 * n : ℕ) : ℤ) := by
      simp [planeProjectiveStringIndex]
      omega
    rw [h, zpow_natCast, Circle.coe_exp, Complex.exp_ofReal_mul_I]
    simp only [Bool.false_eq_true, if_false, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    congr 1
    ring
  · have h : -(2 * planeProjectiveStringIndex true n) = -((2 + 2 * n : ℕ) : ℤ) := by
      simp [planeProjectiveStringIndex]
      omega
    rw [h, zpow_neg, ← inv_zpow, ← Circle.coe_inv, ← Circle.exp_neg, neg_neg,
      zpow_natCast, Circle.coe_exp, Complex.exp_ofReal_mul_I]
    simp only [if_true]
    congr 1
    ring

private theorem planeProjectiveStringVector_rotation (s : Bool) (n : ℕ) (t : ℝ) :
    planeProjectiveFunctionRepresentation (planeDiscreteCircleRotation t).val
      (planeProjectiveStringVector s n) =
      (if s then (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)
        else (Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) ^ (2 + 2 * n) •
        planeProjectiveStringVector s n := by
  simp only [planeDiscreteCircleRotation_eq_planeMatrixRotation, planeProjectiveStringVector,
    map_smul, planeProjectiveMode_rotation, stringIndex_rotation, smul_comm (n.factorial : ℂ)]

/-- The factorial-normalized identification intertwines the full original
orthogonal-plane action. -/
theorem planeProjectiveStringEquiv_compact (g : planeOriginalPlaneCompact) (v : planeDiscreteCarrier) :
    (planeProjectiveStringEquiv (planeDiscreteCompactAction 2 (by decide) g v)).val =
      planeProjectiveFunctionRepresentation g.val (planeProjectiveStringEquiv v).val := by
  let e := (W).subtype.comp planeProjectiveStringEquiv.toLinearMap
  have h (g : planeOriginalPlaneCompact) (s : Bool) (n : ℕ)
      (hgen : g = planeOriginalPlaneReflection ∨ ∃ t, g = planeDiscreteCircleRotation t) :
      e (planeDiscreteCompactAction 2 (by decide) g (planeDiscreteBasis s n)) =
        planeProjectiveFunctionRepresentation g.val (e (planeDiscreteBasis s n)) := by
    rcases hgen with rfl | ⟨t, rfl⟩
    · rw [planeOriginalPlaneReflection_eq_planeMatrixReflection]
      cases s <;>
        simp [e, planeDiscreteCompactAction_reflection_positive,
          planeDiscreteCompactAction_reflection_negative, planeProjectiveStringVector_reflection]
    · cases s <;>
        simp [e, planeDiscreteCompactAction_positive_circle,
          planeDiscreteCompactAction_negative_circle, planeProjectiveStringVector_rotation]
  have hgen (a : planeOriginalPlaneCompact)
      (ha : a = planeOriginalPlaneReflection ∨ ∃ t, a = planeDiscreteCircleRotation t) :
      e.comp (planeDiscreteCompactAction 2 (by decide) a) =
        (planeProjectiveFunctionRepresentation a.val).comp e := by
    apply Finsupp.lhom_ext
    rintro ⟨s,n⟩ c
    rw [← Finsupp.smul_single_one (s,n) c, map_smul, map_smul]
    exact congrArg (c • ·) (h a s n ha)
  obtain ⟨t, rfl | rfl⟩ := planeDiscreteCircleRotation_or_reflection g
  · exact DFunLike.congr_fun (hgen _ (Or.inr ⟨t, rfl⟩)) v
  · let u := planeDiscreteCompactAction 2 (by decide) (planeDiscreteCircleRotation t) v
    change e ((planeDiscreteCompactAction 2 (by decide)
      (planeOriginalPlaneReflection * planeDiscreteCircleRotation t)) v) = _
    rw [map_mul, Module.End.mul_apply]
    change e (planeDiscreteCompactAction 2 (by decide) planeOriginalPlaneReflection u) = _
    calc
      _ = planeProjectiveFunctionRepresentation planeOriginalPlaneReflection.val (e u) :=
        DFunLike.congr_fun (hgen _ (Or.inl rfl)) u
      _ = _ := by
        rw [show e u = planeProjectiveFunctionRepresentation (planeDiscreteCircleRotation t).val (e v) from
          DFunLike.congr_fun (hgen _ (Or.inr ⟨t, rfl⟩)) v]
        change _ = planeProjectiveFunctionRepresentation
          (planeOriginalPlaneReflection.val * (planeDiscreteCircleRotation t).val) (e v)
        rw [map_mul, Module.End.mul_apply]



/-- The linear identification with the two weight strings followed by the
inclusion into the space of continuous based even functions. -/
def planeProjectiveStringMap : planeDiscreteCarrier →ₗ[ℂ] V :=
  (W).subtype.comp planeProjectiveStringEquiv.toLinearMap

@[simp] theorem planeProjectiveStringMap_basis (s : Bool) (n : ℕ) :
    planeProjectiveStringMap (planeDiscreteBasis s n) = planeProjectiveStringVector s n :=
  planeProjectiveStringEquiv_basis s n

private theorem planeProjectiveMode_at_zero : planeProjectiveMode 0 = 0 := by
  apply Subtype.ext
  ext u
  simp [planeProjectiveMode_apply]

theorem planeProjectiveStringMap_H (s : Bool) (n : ℕ) :
    planeProjectiveStringMap (planeDiscreteH 2 (planeDiscreteBasis s n)) =
      ((n.factorial : ℂ) * (2 * (planeProjectiveStringIndex s n : ℂ))) •
        planeProjectiveMode (planeProjectiveStringIndex s n) := by
  rw [planeDiscreteH_basis, map_smul, planeProjectiveStringMap_basis, planeProjectiveStringVector, smul_smul]
  congr 1
  cases s <;> simp [planeDiscreteWeight, planeProjectiveStringIndex] <;> ring

theorem planeProjectiveStringMap_E (s : Bool) (n : ℕ) :
    planeProjectiveStringMap (planeDiscreteE 2 (planeDiscreteBasis s n)) =
      ((n.factorial : ℂ) * (planeProjectiveStringIndex s n : ℂ)) •
        planeProjectiveMode (planeProjectiveStringIndex s n + 1) := by
  cases s with
  | true =>
    rw [planeDiscreteE_positive, planeProjectiveStringMap_basis]
    simp only [planeProjectiveStringVector, planeProjectiveStringIndex, if_true, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ, Int.cast_add, Int.cast_natCast, Int.cast_one]
    rw [mul_comm (n.factorial : ℂ)]
  | false =>
    cases n with
    | zero =>
      simp [planeDiscreteE_negative_zero, planeProjectiveStringIndex, planeProjectiveMode_at_zero]
    | succ n =>
      rw [planeDiscreteE_negative_succ, map_smul, planeProjectiveStringMap_basis]
      simp only [planeProjectiveStringVector, planeProjectiveStringIndex, Bool.false_eq_true, if_false,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Int.cast_neg, Int.cast_add,
        Int.cast_natCast, Int.cast_one, smul_smul]
      congr 1 <;> ring

theorem planeProjectiveStringMap_F (s : Bool) (n : ℕ) :
    planeProjectiveStringMap (planeDiscreteF 2 (planeDiscreteBasis s n)) =
      (-(n.factorial : ℂ) * (planeProjectiveStringIndex s n : ℂ)) •
        planeProjectiveMode (planeProjectiveStringIndex s n - 1) := by
  cases s with
  | false =>
    rw [planeDiscreteF_negative, planeProjectiveStringMap_basis]
    simp only [planeProjectiveStringVector, planeProjectiveStringIndex, Bool.false_eq_true, if_false,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Int.cast_neg, Int.cast_add,
      Int.cast_natCast, Int.cast_one]
    congr 1 <;> ring
  | true =>
    cases n with
    | zero =>
      simp [planeDiscreteF_positive_zero, planeProjectiveStringIndex, planeProjectiveMode_at_zero]
    | succ n =>
      rw [planeDiscreteF_positive_succ, map_smul, planeProjectiveStringMap_basis]
      simp only [planeProjectiveStringVector, planeProjectiveStringIndex, if_true,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Int.cast_add,
        Int.cast_natCast, Int.cast_one, smul_smul]
      congr 1 <;> ring


end ClassicalFPP.SectionFour.RealPlane

