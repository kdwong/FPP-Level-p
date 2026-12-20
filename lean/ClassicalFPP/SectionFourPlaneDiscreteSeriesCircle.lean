import ClassicalFPP.SectionFourPlaneDiscreteSeriesSmooth
import ClassicalFPP.SplitSymplecticEndRankOneRotationCompact
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymmetricPowerPairing

/-! Circle weights in the compact orthogonal-plane constituents. -/

noncomputable section

open Matrix Representation Langlands.RealCoveringGroups
open scoped Matrix TensorProduct Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RealPlane

private def planeDiscreteSpecialRotation (t : ℝ) :
    ↥(Matrix.specialOrthogonalGroup (Fin 2) ℝ) :=
  ⟨(sl2Rotation t).val,
    Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨sl2Rotation_mem_orthogonalGroup t, (sl2Rotation t).property⟩⟩

/-- The standard circle inside the actual orthogonal plane. -/
def planeDiscreteCircleRotation (t : ℝ) : planeOriginalPlaneCompact :=
  (typeASpecialOrthogonalToDeterminantKernel
    (J := Fin 2) (planeDiscreteSpecialRotation t)).val

theorem planeDiscreteCircleRotation_matrix (t : ℝ) :
    planeDiscreteCompactMatrix (planeDiscreteCircleRotation t) =
      ((sl2Rotation t).val : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ) := by
  rfl

/-- The positive defining vector has circle weight one. -/
theorem planeDiscreteDefining_positive_circle (t : ℝ) :
    planeDiscreteDefiningRepresentation (planeDiscreteCircleRotation t)
      planeDiscreteDefiningPositive =
        ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) •
          planeDiscreteDefiningPositive := by
  ext i
  fin_cases i <;>
    simp [planeDiscreteDefiningRepresentation, planeDiscreteCircleRotation_matrix,
      planeDiscreteDefiningPositive, sl2Rotation, Matrix.mulVec,
      Matrix.vecHead, Matrix.vecTail, smul_eq_mul] <;>
    ring_nf <;>
    norm_num [Complex.I_sq]

/-- The negative defining vector has circle weight minus one. -/
theorem planeDiscreteDefining_negative_circle (t : ℝ) :
    planeDiscreteDefiningRepresentation (planeDiscreteCircleRotation t)
      planeDiscreteDefiningNegative =
        ((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) •
          planeDiscreteDefiningNegative := by
  ext i
  fin_cases i <;>
    simp [planeDiscreteDefiningRepresentation, planeDiscreteCircleRotation_matrix,
      planeDiscreteDefiningNegative, sl2Rotation, Matrix.mulVec,
      Matrix.vecHead, Matrix.vecTail, smul_eq_mul] <;>
    ring_nf <;>
    norm_num [Complex.I_sq]

/-- The positive pure tensor in the `j`th symmetric power. -/
def planeDiscretePositiveTensor (j : ℕ) : Sym[ℂ]^j (Fin 2 → ℂ) :=
  SymmetricPower.tprod ℂ (fun _ : Fin j => planeDiscreteDefiningPositive)

/-- The negative pure tensor in the `j`th symmetric power. -/
def planeDiscreteNegativeTensor (j : ℕ) : Sym[ℂ]^j (Fin 2 → ℂ) :=
  SymmetricPower.tprod ℂ (fun _ : Fin j => planeDiscreteDefiningNegative)

private theorem planeDiscretePureTensor_ne_zero (j : ℕ)
    (v : Fin 2 → ℂ) (hv : v 0 = 1) :
    SymmetricPower.tprod ℂ (fun _ : Fin j => v) ≠ 0 := by
  let φ : Module.Dual ℂ (Fin 2 → ℂ) := LinearMap.proj 0
  obtain ⟨P, hP, _⟩ := exists_symmetricPower_dual_pairing (V := Fin 2 → ℂ) j
  intro hz
  have h := hP (fun _ : Fin j => φ) (fun _ : Fin j => v)
  rw [hz, map_zero] at h
  have hφ : φ v = 1 := hv
  simp only [hφ, Finset.prod_const, one_pow] at h
  have hs : (∑ _ : Equiv.Perm (Fin j), (1 : ℂ)) = (j.factorial : ℂ) := by
    simp [Finset.sum_const, Fintype.card_perm]
  rw [hs, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))] at h
  exact zero_ne_one h

theorem planeDiscretePositiveTensor_ne_zero (j : ℕ) :
    planeDiscretePositiveTensor j ≠ 0 :=
  planeDiscretePureTensor_ne_zero j planeDiscreteDefiningPositive rfl

theorem planeDiscreteNegativeTensor_ne_zero (j : ℕ) :
    planeDiscreteNegativeTensor j ≠ 0 :=
  planeDiscretePureTensor_ne_zero j planeDiscreteDefiningNegative rfl

theorem planeDiscretePositiveTensor_circle (j : ℕ)
    (R : Representation ℂ planeOriginalPlaneCompact (Sym[ℂ]^j (Fin 2 → ℂ)))
    (hR : ∀ g (x : Fin j → (Fin 2 → ℂ)),
      R g (SymmetricPower.tprod ℂ x) =
        SymmetricPower.tprod ℂ (planeDiscreteDefiningRepresentation g ∘ x))
    (t : ℝ) :
    R (planeDiscreteCircleRotation t) (planeDiscretePositiveTensor j) =
      (((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) ^ j) •
        planeDiscretePositiveTensor j := by
  let c : ℂ := (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)
  rw [planeDiscretePositiveTensor, hR]
  have hh : (planeDiscreteDefiningRepresentation (planeDiscreteCircleRotation t) ∘
      fun _ : Fin j => planeDiscreteDefiningPositive) =
      fun _ => c • planeDiscreteDefiningPositive := by
    funext i
    exact planeDiscreteDefining_positive_circle t
  rw [hh]
  simpa [c, Finset.prod_const] using
    (SymmetricPower.tprod ℂ (ι := Fin j) (M := Fin 2 → ℂ)).map_smul_univ
      (fun _ => c) (fun _ => planeDiscreteDefiningPositive)

theorem planeDiscreteNegativeTensor_circle (j : ℕ)
    (R : Representation ℂ planeOriginalPlaneCompact (Sym[ℂ]^j (Fin 2 → ℂ)))
    (hR : ∀ g (x : Fin j → (Fin 2 → ℂ)),
      R g (SymmetricPower.tprod ℂ x) =
        SymmetricPower.tprod ℂ (planeDiscreteDefiningRepresentation g ∘ x))
    (t : ℝ) :
    R (planeDiscreteCircleRotation t) (planeDiscreteNegativeTensor j) =
      (((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) ^ j) •
        planeDiscreteNegativeTensor j := by
  let c : ℂ := (Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)
  rw [planeDiscreteNegativeTensor, hR]
  have hh : (planeDiscreteDefiningRepresentation (planeDiscreteCircleRotation t) ∘
      fun _ : Fin j => planeDiscreteDefiningNegative) =
      fun _ => c • planeDiscreteDefiningNegative := by
    funext i
    exact planeDiscreteDefining_negative_circle t
  rw [hh]
  simpa [c, Finset.prod_const] using
    (SymmetricPower.tprod ℂ (ι := Fin j) (M := Fin 2 → ℂ)).map_smul_univ
      (fun _ => c) (fun _ => planeDiscreteDefiningNegative)

end ClassicalFPP.SectionFour.RealPlane
