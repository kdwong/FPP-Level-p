import ClassicalFPP.SectionFourOriginalTwistWeights
import ClassicalFPP.SectionFourOriginalShiftedDominance

/-! The determinant character weight for an arbitrary original grading,
computed through a compact Cartan tangent with its actual inclusion. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "P" => originalSymplecticCartanPair n
local notation "𝔱" => originalNativeCompactCartan n
local notation "𝔤" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ

private theorem graded_basis_parameter (i : Fin n) :
    originalNativeCompactCartanBasis n i =
      originalNativeCompactCartanParameter n (Pi.single i 1) := by
  apply Subtype.ext
  apply (originalNativeCompactLieEquiv n).injective
  have hcast : (fun j : Fin n ↦ ((Pi.single i (1 : ℝ) : Fin n → ℝ) j : ℂ)) =
      Pi.single i (1 : ℂ) := by
    ext j
    by_cases hj : j = i <;> simp [Pi.single_apply, hj, eq_comm]
  exact (originalNativeCompactCartanBasis_matrix n i).trans
    ((originalNativeCompactLieEquiv_parameter n (Pi.single i 1)).trans
      (congrArg Matrix.diagonal hcast)).symm

private theorem graded_determinant_parameter (c v : Fin n → ℝ) (a : ℝ) (ha : 0 < a)
    (Y : originalRotationLeviLie n c) (hY : Y.val = originalNativeParameterElement n v) :
    (originalContentLeviDeterminantCharacter n c a).differential Y =
      ((n + 1 : ℕ) : ℂ) * ∑ j : ContentLeviLevelAxes n c a, (c j.val / a : ℂ) * (v j.val : ℂ) := by
  rw [originalContentLeviDeterminant_factor_trace n c a ha]
  apply congrArg (fun z : ℂ ↦ ((n + 1 : ℕ) : ℂ) * z)
  change (∑ j : ContentLeviLevelAxes n c a, originalContentLeviFactorLie n c a ha Y j j) = _
  apply Finset.sum_congr rfl
  intro j _
  rw [originalContentLeviFactorLie_entry, hY, originalNativeParameterElement_matrix]
  norm_num [SectionSix.weightedRotation, Matrix.fromBlocks, Matrix.smul_apply,
    Complex.ext_iff] <;> ring

private theorem graded_sum_level_axis (c : Fin n → ℝ) (a : ℝ) (i : Fin n) :
    (∑ j : ContentLeviLevelAxes n c a,
      (c j.val / a : ℂ) * (((Pi.single i (1 : ℝ) : Fin n → ℝ) j.val) : ℂ)) =
        if |c i| = a then (c i / a : ℂ) else 0 := by
  by_cases hi : |c i| = a
  · rw [if_pos hi]
    let k : ContentLeviLevelAxes n c a := ⟨i, hi⟩
    rw [Finset.sum_eq_single k]
    · simp [k]
    · intro j _ hj
      have hji : j.val ≠ i := fun h ↦ hj (Subtype.ext h)
      simp [Pi.single_apply, hji, Ne.symm hji]
    · exact fun hk ↦ (hk (Finset.mem_univ k)).elim
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro j _
    have hji : j.val ≠ i := fun h ↦ hi (h ▸ j.property)
    simp [Pi.single_apply, hji, Ne.symm hji]

/-- The compact Cartan weight of the actual determinant character at
one positive absolute grading level. -/
def originalGradedDeterminantWeight (c : Fin n → ℝ) (a : ℝ)
    (t : (𝔱) →ₗ[ℂ] AlgebraicGroupLieAlgebra ℂ
      (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)) : Module.Dual ℂ (𝔱) :=
  (originalContentLeviDeterminantCharacter n c a).differential.toLinearMap.comp
    ((originalGradedLeviPair n c).inclusion.toLinearMap.comp t)

/-- The determinant differential has its literal original native
coordinates for every grading, including zero and unselected axes. -/
theorem originalGradedDeterminantWeight_coordinates
    (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a)
    (t : (𝔱) →ₗ[ℂ] AlgebraicGroupLieAlgebra ℂ
      (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c))
    (ht : ∀ T : (𝔱), ((originalGradedLeviPair n c).inclusion (t T) : 𝔤) =
      ((T.val : (P).k) : 𝔤)) (i : Fin n) :
    originalNativeCompactWeightCoordinates n (originalGradedDeterminantWeight n c a t) i =
      ((n + 1 : ℕ) : ℂ) * (if |c i| = a then (c i / a : ℂ) else 0) := by
  let Y := (originalGradedLeviPair n c).inclusion (t (originalNativeCompactCartanBasis n i))
  have hY : (Y : 𝔤) = originalNativeParameterElement n (Pi.single i 1) :=
    (ht _).trans (congrArg (fun T : (𝔱) ↦ ((T.val : (P).k) : 𝔤)) (graded_basis_parameter n i))
  change (originalContentLeviDeterminantCharacter n c a).differential Y = _
  exact (graded_determinant_parameter n c (Pi.single i 1) a ha Y hY).trans
    (congrArg (fun z : ℂ ↦ ((n + 1 : ℕ) : ℂ) * z) (graded_sum_level_axis n c a i))

variable (c : Fin n → ℝ) (hs : ∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1)
  (t : originalNativeCompactCartan n →ₗ[ℂ]
    AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c))
  (ht : ∀ T : originalNativeCompactCartan n,
    ((originalGradedLeviPair n c).inclusion (t T) :
      ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) =
    ((T.val : (originalSymplecticCartanPair n).k) : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ))

include hs ht

/-- For a ternary grading, the determinant weight is the prescribed
multiple of that grading in the original native weight coordinates. -/
theorem originalGradedDeterminantWeight_coarse_eq :
    originalGradedDeterminantWeight n c 1 t =
      (n + 1 : ℕ) • originalNativeCompactWeight n (fun i ↦ (c i : ℂ)) := by
  apply originalNativeCompactWeightCoordinates_injective n
  ext i
  rw [originalGradedDeterminantWeight_coordinates n c 1 zero_lt_one t ht i]
  simp only [map_nsmul, originalNativeCompactWeight_coordinates, Pi.smul_apply, nsmul_eq_mul]
  rcases hs i with hi | hi | hi <;> rw [hi] <;> norm_num

set_option maxHeartbeats 700000 in
/-- Pairing the coarse determinant weight with any compact weight is
evaluation on the actual grading element, with the prescribed scalar. -/
theorem originalGradedDeterminantWeight_coarse_form (η : Module.Dual ℂ (𝔱)) :
    originalNativeCompactWeightForm n (originalGradedDeterminantWeight n c 1 t) η =
      ((n + 1 : ℕ) : ℝ) * (η (originalNativeCompactCartanParameter n c)).re := by
  rw [originalGradedDeterminantWeight_coarse_eq n c hs t ht]
  simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
  rw [originalNativeCompactWeightForm_real_evaluation]

end ClassicalFPP.SectionFour
