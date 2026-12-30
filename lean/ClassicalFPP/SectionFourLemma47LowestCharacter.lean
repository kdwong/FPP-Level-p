import ClassicalFPP.SectionFourLemma47CompactReflectionProduct
import ClassicalFPP.SectionFourLemma47PlaneTensorWeights
import ClassicalFPP.SectionFourLemma47DiagonalConjugation

/-! The distinguished character on rotations, line signs, and the residual factor. -/

noncomputable section

open Matrix WithConv LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

/-- The character of degree $k$ on the complex rotation subgroup of a plane. -/
def lemma47PlaneDegreeCharacter (k : ℕ) : planeComplexRotations →* ℂˣ :=
  (powMonoidHom k).comp planeComplexDiagonalEquiv.symm.toMonoidHom

private theorem reflection_action_inverse (p : planeComplexRotations) (r : planeComplexReflections)
    (hr : r.val = planeComplexReflection) : planeComplexReflectionAction r p = p⁻¹ := by
  obtain ⟨z, rfl⟩ := planeComplexDiagonalEquiv.surjective p
  apply Subtype.ext
  change r.val * planeComplexDiagonalHom z * r.val⁻¹ = (planeComplexDiagonalHom z)⁻¹
  rw [hr, planeComplexReflection_conjugates_diagonal, map_inv]

private theorem reflection_inv_eq_self (r : planeComplexReflections) : r⁻¹ = r := by
  have h : r.val = 1 ∨ r.val = planeComplexReflection := r.property
  apply Subtype.ext
  change r.val⁻¹ = r.val
  rcases h with h | h
  · rw [h, inv_one]
  · rw [h]
    exact inv_eq_of_mul_eq_one_right planeComplexReflection_square

/-- The reflection conjugates of a positive plane character are distinct. -/
theorem lemma47_complexPlane_reflectedCharacter_injective (k : ℕ) (hk : 0 < k) :
    Function.Injective (reflectedCharacter planeComplexReflectionAction
      ((Units.coeHom ℂ).comp (lemma47PlaneDegreeCharacter k))) := by
  intro a b h
  have ha : a.val = 1 ∨ a.val = planeComplexReflection := a.property
  have hb : b.val = 1 ∨ b.val = planeComplexReflection := b.property
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact Subtype.ext (ha.trans hb.symm)
  · have h0 : a = 1 := Subtype.ext ha
    have hes (z : ℂˣ) : ((z ^ (k : ℤ)).val : ℂ) = ((z ^ (-(k : ℤ))).val : ℂ) := by
      have he := DFunLike.congr_fun h (planeComplexDiagonalEquiv z)
      change ((lemma47PlaneDegreeCharacter k (planeComplexReflectionAction a⁻¹ (planeComplexDiagonalEquiv z))) : ℂ) =
        ((lemma47PlaneDegreeCharacter k (planeComplexReflectionAction b⁻¹ (planeComplexDiagonalEquiv z))) : ℂ) at he
      rw [h0, inv_one, map_one, MulAut.one_apply, reflection_inv_eq_self b, reflection_action_inverse _ b hb] at he
      change (((planeComplexDiagonalEquiv.symm (planeComplexDiagonalEquiv z)) ^ k).val : ℂ) =
        (((planeComplexDiagonalEquiv.symm ((planeComplexDiagonalEquiv z)⁻¹)) ^ k).val : ℂ) at he
      rw [map_inv, MulEquiv.symm_apply_apply] at he
      simpa only [zpow_natCast, _root_.zpow_neg, inv_pow] using he
    have hk' := lemma47_complexPowerCharacter_exponents (k : ℤ) (-(k : ℤ)) hes
    omega
  · have h0 : b = 1 := Subtype.ext hb
    have hes (z : ℂˣ) : ((z ^ (k : ℤ)).val : ℂ) = ((z ^ (-(k : ℤ))).val : ℂ) := by
      have he := DFunLike.congr_fun h.symm (planeComplexDiagonalEquiv z)
      change ((lemma47PlaneDegreeCharacter k (planeComplexReflectionAction b⁻¹ (planeComplexDiagonalEquiv z))) : ℂ) =
        ((lemma47PlaneDegreeCharacter k (planeComplexReflectionAction a⁻¹ (planeComplexDiagonalEquiv z))) : ℂ) at he
      rw [h0, inv_one, map_one, MulAut.one_apply, reflection_inv_eq_self a, reflection_action_inverse _ a ha] at he
      change (((planeComplexDiagonalEquiv.symm (planeComplexDiagonalEquiv z)) ^ k).val : ℂ) =
        (((planeComplexDiagonalEquiv.symm ((planeComplexDiagonalEquiv z)⁻¹)) ^ k).val : ℂ) at he
      rw [map_inv, MulEquiv.symm_apply_apply] at he
      simpa only [zpow_natCast, _root_.zpow_neg, inv_pow] using he
    have hk' := lemma47_complexPowerCharacter_exponents (k : ℤ) (-(k : ℤ)) hes
    omega
  · exact Subtype.ext (ha.trans hb.symm)

variable {R j b m : ℕ}
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp

private def signProductCharacter (A : ℕ) : ((Fin j ⊕ Fin b) → rootsOfUnity 2 ℂ) →* ℂˣ where
  toFun s := ∏ i, (s i).val ^ Sum.elim (fun _ ↦ A) (fun _ ↦ A - 1) i
  map_one' := by simp
  map_mul' x y := by simp only [Pi.mul_apply, Subgroup.coe_mul, mul_pow, Finset.prod_mul_distrib]

private def residualDeterminantPower (A : ℕ) :
    WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m) →ₐ[ℂ] ℂ) →* ℂˣ :=
  (powMonoidHom A).comp ((Matrix.GeneralLinearGroup.det).comp (originalNativeSymplecticMatrixCoordinates m).points)

private def spectatorCharacter (A : ℕ) : Lemma47CompactSpectators j b m →* ℂˣ :=
  ((signProductCharacter (j := j) (b := b) A).comp (MonoidHom.fst _ _)) *
    ((residualDeterminantPower (m := m) A).comp (MonoidHom.snd _ _))

/-- The product character specified by the lowest types of the inducing factors. -/
def lemma47LowestCompactCharacter (A : ℕ) (k : Fin R → ℕ) : Lemma47CompactRotationProduct R j b m →* ℂˣ :=
  productReflectionCharacter (H := Lemma47CompactSpectators j b m) (fun i ↦ lemma47PlaneDegreeCharacter (k i))
    (spectatorCharacter (m := m) (j := j) (b := b) A)

/-- The whole product character has distinct conjugates under the plane reflections. -/
theorem lemma47Lowest_reflectedCharacter_injective (A : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i) :
    Function.Injective (reflectedCharacter (D := Lemma47CompactRotationProduct R j b m)
      (F := Lemma47CompactReflectionProduct R) (lemma47CompactReflectionAction R j b m)
      ((Units.coeHom ℂ).comp (lemma47LowestCompactCharacter (m := m) (j := j) (b := b) A k))) := by
  let h := spectatorCharacter (m := m) (j := j) (b := b) A
  have he : (Units.coeHom ℂ).comp (lemma47LowestCompactCharacter (m := m) (j := j) (b := b) A k) =
      productReflectionCharacter (H := Lemma47CompactSpectators j b m)
        (fun i ↦ (Units.coeHom ℂ).comp (lemma47PlaneDegreeCharacter (k i)))
        ((Units.coeHom ℂ).comp h) := by
    ext x
    simp [lemma47LowestCompactCharacter, productReflectionCharacter, h, map_prod, Units.val_mul]
  rw [he]
  exact product_reflectedCharacter_injective _ _ _ (fun i ↦ lemma47_complexPlane_reflectedCharacter_injective (k i) (hk i))

/-- The torus parameter of a rotation in its isotropic coordinates. -/
abbrev lemma47RotationParameter (x : Lemma47CompactRotationProduct R j b m) (i : Fin R) : ℂˣ :=
  planeComplexDiagonalEquiv.symm (x.1 i)

/-- The line sign, regarded as a complex unit. -/
abbrev lemma47RotationSign (x : Lemma47CompactRotationProduct R j b m) (i : Fin j ⊕ Fin b) : ℂˣ := (x.2.1 i).val

theorem lemma47RotationSign_square (x : Lemma47CompactRotationProduct R j b m) (i : Fin j ⊕ Fin b) :
    (lemma47RotationSign x i : ℂ) ^ 2 = 1 :=
  (mem_rootsOfUnity' 2 (lemma47RotationSign x i)).mp (x.2.1 i).property

/-- The product formula for the distinguished rotation character. -/
theorem lemma47LowestCompactCharacter_apply (A : ℕ) (k : Fin R → ℕ) (x : Lemma47CompactRotationProduct R j b m) :
    (lemma47LowestCompactCharacter A k x : ℂ) =
      (∏ i, (lemma47RotationParameter x i : ℂ) ^ k i) *
        ((∏ i, (lemma47RotationSign x (.inl i) : ℂ) ^ A) *
          ((∏ i, (lemma47RotationSign x (.inr i) : ℂ) ^ (A - 1)) *
           (((originalNativeSymplecticMatrixCoordinates m).points x.2.2).val.det ^ A))) := by
  simp only [lemma47LowestCompactCharacter, productReflectionCharacter, MonoidHom.mul_apply,
    MonoidHom.comp_apply, lemma47PlaneDegreeCharacter, powMonoidHom_apply, Units.val_mul,
    map_prod, Units.val_pow_eq_pow_val]
  simp [spectatorCharacter, signProductCharacter, residualDeterminantPower, Fintype.prod_sum_type, mul_assoc]

end ClassicalFPP.SectionFour
