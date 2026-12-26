import ClassicalFPP.SplitSymplecticEndActiveShear

/-! Extension of the active-shear comparison to complex parabolic coordinates. -/

noncomputable section

open Matrix
open scoped Matrix
set_option autoImplicit false

namespace ClassicalFPP.SplitSymplecticEnd

/-- The conjugated real matrix, regarded as a complex matrix. -/
def activeShearComplexTangent (m : ℕ)
    (Y : Matrix (Fin (m + 1) ⊕ Fin (m + 1))
      (Fin (m + 1) ⊕ Fin (m + 1)) ℝ) :
    Matrix (Fin (m + 1) ⊕ Fin (m + 1))
      (Fin (m + 1) ⊕ Fin (m + 1)) ℂ :=
  (activeShearMatrix (m + 1) 0 * Y *
    activeShearInverseMatrix (m + 1) 0).map (algebraMap ℝ ℂ)

theorem activeShearComplexTangent_line (m : ℕ)
    (Y : Matrix (Fin (m + 1) ⊕ Fin (m + 1))
      (Fin (m + 1) ⊕ Fin (m + 1)) ℝ)
    (b : ℝ)
    (hY : Y *ᵥ (Pi.single (Sum.inl (0 : Fin (m + 1))) (1 : ℝ)) =
      b • Pi.single (Sum.inl (0 : Fin (m + 1))) (1 : ℝ)) :
    activeShearComplexTangent m Y *ᵥ endLine (0 : Fin (m + 1)) =
      ((algebraMap ℝ ℂ) b) • endLine (0 : Fin (m + 1)) := by
  have hreal := activeShear_conjugate_line_linear m Y b hY
  let v : (Fin (m + 1) ⊕ Fin (m + 1)) → ℝ :=
    Sum.elim (Pi.single 0 1) (Pi.single 0 1)
  change (activeShearMatrix (m + 1) 0 * Y *
    activeShearInverseMatrix (m + 1) 0) *ᵥ v = b • v at hreal
  funext j
  have hv : ((algebraMap ℝ ℂ) ∘ v) =
      endLine (0 : Fin (m + 1)) := by
    funext k
    rcases k with k | k <;> by_cases hk : k = 0 <;>
      simp [v, endLine, hk]
  have hmap := RingHom.map_mulVec (algebraMap ℝ ℂ)
    (activeShearMatrix (m + 1) 0 * Y *
      activeShearInverseMatrix (m + 1) 0) v j
  rw [hreal] at hmap
  rw [hv] at hmap
  have hvj := congrFun hv j
  change (algebraMap ℝ ℂ) (v j) = (endLine 0) j at hvj
  rw [Pi.smul_apply, smul_eq_mul, map_mul, hvj] at hmap
  change (activeShearComplexTangent m Y *ᵥ endLine 0) j =
    (((algebraMap ℝ ℂ) b) • endLine 0) j
  simpa only [activeShearComplexTangent, Pi.smul_apply,
    smul_eq_mul] using hmap.symm

theorem activeShearComplexTangent_residual (m : ℕ)
    (Y : Matrix (Fin (m + 1) ⊕ Fin (m + 1))
      (Fin (m + 1) ⊕ Fin (m + 1)) ℝ) :
    (activeShearComplexTangent m Y).submatrix
      (realEndResidualIndex m) (realEndResidualIndex m) =
    (Y.submatrix (realEndResidualIndex m)
      (realEndResidualIndex m)).map (algebraMap ℝ ℂ) := by
  ext a b
  exact congrArg (algebraMap ℝ ℂ)
    (congrFun (congrFun (activeShear_conjugate_residual m Y) a) b)

/-- The successor coordinates identify the original residual symplectic space
with the complementary coordinates of the complex parabolic. -/
def activeResidualIndex (m : ℕ) :
    (Fin m ⊕ Fin m) →
      ({j : Fin (m + 1) // j ≠ 0} ⊕ {j : Fin (m + 1) // j ≠ 0}) :=
  Sum.map (fun j => ⟨j.succ, Fin.succ_ne_zero j⟩)
    (fun j => ⟨j.succ, Fin.succ_ne_zero j⟩)

theorem residualIndex_activeResidualIndex (m : ℕ)
    (u : Fin m ⊕ Fin m) :
    residualIndex (0 : Fin (m + 1)) (activeResidualIndex m u) =
      realEndResidualIndex m u := by
  cases u <;> rfl

theorem endResidualLieHom_activeShearComplexTangent (m : ℕ)
    (Y : Matrix (Fin (m + 1) ⊕ Fin (m + 1))
      (Fin (m + 1) ⊕ Fin (m + 1)) ℝ)
    (a : endLineStabilizer (0 : Fin (m + 1)))
    (ha : a.val = activeShearComplexTangent m Y)
    (u v : Fin m ⊕ Fin m) :
    (endResidualLieHom 0 a).val (activeResidualIndex m u)
      (activeResidualIndex m v) =
    (algebraMap ℝ ℂ) (Y (realEndResidualIndex m u)
      (realEndResidualIndex m v)) := by
  change a.val (residualIndex 0 (activeResidualIndex m u))
    (residualIndex 0 (activeResidualIndex m v)) = _
  rw [ha, residualIndex_activeResidualIndex,
    residualIndex_activeResidualIndex]
  exact congrFun (congrFun (activeShearComplexTangent_residual m Y) u) v

theorem endLineCharacter_activeShearComplexTangent (m : ℕ)
    (Y : Matrix (Fin (m + 1) ⊕ Fin (m + 1))
      (Fin (m + 1) ⊕ Fin (m + 1)) ℝ)
    (b : ℝ)
    (hY : Y *ᵥ (Pi.single (Sum.inl (0 : Fin (m + 1))) (1 : ℝ)) =
      b • Pi.single (Sum.inl (0 : Fin (m + 1))) (1 : ℝ))
    (a : endLineStabilizer (0 : Fin (m + 1)))
    (ha : a.val = activeShearComplexTangent m Y) :
    endLineCharacter 0 a = (algebraMap ℝ ℂ) b := by
  apply endLineCharacter_eq
  rw [ha]
  exact activeShearComplexTangent_line m Y b hY

end ClassicalFPP.SplitSymplecticEnd
