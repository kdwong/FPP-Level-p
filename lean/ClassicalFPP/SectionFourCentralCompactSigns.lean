import ClassicalFPP.SectionFourCentralExteriorRational
import ClassicalFPP.SectionFourGeneralLinearEvaluation

/-! The coordinate-sign characters in the original compact representation. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

def centralSignUnit {I : Type*} [Fintype I] [DecidableEq I] (ε : I → ℤˣ) :
    Matrix.GeneralLinearGroup I ℂ where
  val := Matrix.diagonal (fun i ↦ ((ε i : ℤ) : ℂ))
  inv := Matrix.diagonal (fun i ↦ (((ε i)⁻¹ : ℤˣ) : ℤ))
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      have h := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : ℂ)) (mul_inv_cancel (ε i))
      simpa only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
        Units.val_mul, Int.cast_mul, Units.val_one, Int.cast_one] using h
    · simp [hij]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      have h := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : ℂ)) (inv_mul_cancel (ε i))
      simpa only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
        Units.val_mul, Int.cast_mul, Units.val_one, Int.cast_one] using h
    · simp [hij]

def centralCompactSignPoint (n : ℕ) (ε : Fin n → ℤˣ) :
    (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₐ[ℂ] ℂ :=
  (generalLinearComplexPoint n (centralSignUnit ε)).ofConv.comp
    (centralNativeCompactCoordinateEquiv n).symm.toAlgEquiv.toAlgHom

theorem centralCompactSignPoint_matrix (n : ℕ) (ε : Fin n → ℤˣ) :
    ((compactUniversalCayleyMatrix n).toBlocks₂₂).map (centralCompactSignPoint n ε) =
      Matrix.diagonal (fun i ↦ ((ε i : ℤ) : ℂ)) := by
  rw [← centralNativeCompactCoordinateMatrix]
  ext i j
  change (generalLinearComplexPoint n (centralSignUnit ε)).ofConv
    ((centralNativeCompactCoordinateEquiv n).symm
      ((centralNativeCompactCoordinateEquiv n) (TauCeti.GeneralLinear.genericMatrix ℂ n i j))) = _
  rw [BialgEquiv.symm_apply_apply, generalLinearComplexPoint_matrix]
  rfl

theorem centralCompactExterior_sign (n k : ℕ) (ε : Fin n → ℤˣ) :
    atPoint (centralCompactSignPoint n ε) (centralNativeCompactExterior n k) =
      exteriorLineSignAction k ε := by
  rw [exteriorPower_atPoint]
  have h : atPoint (centralCompactSignPoint n ε) (centralNativeCompactDefining n) =
      (Matrix.diagonal (fun i ↦ ((ε i : ℤ) : ℂ))).toLin' := by
    apply LinearMap.ext
    intro v
    rw [show atPoint (centralCompactSignPoint n ε) (centralNativeCompactDefining n) v =
        ((compactUniversalCayleyMatrix n).toBlocks₂₂.map (centralCompactSignPoint n ε)).toLin' v from
      centralNativeCompactDefining_component n (centralCompactSignPoint n ε).toLinearMap v]
    rw [centralCompactSignPoint_matrix]
  rw [h]
  rfl

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) :=
  isKilling_complexification

/-- Every coordinate-sign character in the original compact highest type
is the product of exactly k distinct coordinate signs. -/
theorem original_compact_exterior_eigencharacter {n k : ℕ} (hk : k ≤ n + 1)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1)
        (fun i ↦ ((if i.val < k then 1 else 0 : ℤ) : ℂ))))
    (χ : (Fin (n + 1) → ℤˣ) →* ℂ)
    (v : Fin δ.dim → ℂ) (hv : v ≠ 0)
    (heigen : ∀ ε, atPoint (centralCompactSignPoint (n + 1) ε) δ.action v = χ ε • v) :
    ∃! S : Set.powersetCard (Fin (n + 1)) k, χ = lineSignCharacter S.val := by
  letI := δ.action
  letI := centralNativeCompactExterior (n + 1) k
  obtain ⟨f, hf⟩ := original_compact_exterior_rational_embedding hk δ hδ
  apply exteriorLineSign_eigencharacter χ (f v) (by
    intro hz
    exact hv (hf (hz.trans (map_zero f.toLinearMap).symm)))
  intro ε
  rw [← centralCompactExterior_sign]
  have h := atPoint_natural (centralCompactSignPoint (n + 1) ε) f.toLinearMap f.map_coact v
  change atPoint (centralCompactSignPoint (n + 1) ε) (centralNativeCompactExterior (n + 1) k) (f v) =
    f (atPoint (centralCompactSignPoint (n + 1) ε) δ.action v) at h
  rw [heigen, map_smul] at h
  exact h

/-- The prescribed original compact highest type contains its stated
fine coordinate-sign character; existence is a conclusion. -/
theorem original_compact_exterior_highest_sign_character {n k : ℕ} (hk : k ≤ n + 1)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1)
        (fun i ↦ ((if i.val < k then 1 else 0 : ℤ) : ℂ)))) :
    ∃ v : Fin δ.dim → ℂ, v ≠ 0 ∧ ∀ ε,
      atPoint (centralCompactSignPoint (n + 1) ε) δ.action v =
        lineSignCharacter (centralExteriorSubset hk).val ε • v := by
  letI := δ.action
  letI := centralNativeCompactExterior (n + 1) k
  obtain ⟨f, hf, v, hv, hfv⟩ := original_compact_exterior_highest_rational_embedding hk δ hδ
  refine ⟨v, hv, ?_⟩
  intro ε
  apply hf
  have he := atPoint_natural (centralCompactSignPoint (n + 1) ε) f.toLinearMap f.map_coact v
  change atPoint (centralCompactSignPoint (n + 1) ε) (centralNativeCompactExterior (n + 1) k) (f v) =
    f (atPoint (centralCompactSignPoint (n + 1) ε) δ.action v) at he
  rw [← he, map_smul, hfv, centralCompactExterior_sign]
  exact exteriorLineSign_basis k ε (centralExteriorSubset hk)

end ClassicalFPP.SectionFour
