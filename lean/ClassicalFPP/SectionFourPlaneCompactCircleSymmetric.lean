import ClassicalFPP.SectionFourPlaneCompactSymmetricPowers
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactPlaneRotation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymmetricPowerPairing

/-! Circle weights in symmetric powers of the defining orthogonal action. -/

noncomputable section
open Matrix
open Langlands.RealCoveringGroups
open scoped Matrix TensorProduct
set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RealPlane

/-- Rotation of the original compact group in the first coordinate plane. -/
def planeCircleRotation (t : ℝ) : planeCompactGroup :=
  typeACompactPlaneRotation (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3) t

theorem planeCircleRotation_matrix (t : ℝ) :
    (planeCircleRotation t).val =
      !![Real.cos t, Real.sin t, 0;
         -Real.sin t, Real.cos t, 0;
         0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeCircleRotation, typeACompactPlaneRotation_matrix,
      Matrix.fromBlocks, Matrix.submatrix, finSumFinEquiv,
      Fin.addCases, Sum.elim, sl2Rotation]

/-- A highest circle-weight vector in the complex defining representation. -/
def planeDefiningHighest : Fin 3 → ℂ := ![1, Complex.I, 0]

theorem planeDefiningHighest_circle (t : ℝ) :
    planeDefiningRepresentation (planeCircleRotation t) planeDefiningHighest =
      ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) • planeDefiningHighest := by
  change (planeCompactMatrix (planeCircleRotation t)).mulVec planeDefiningHighest = _
  funext i
  fin_cases i <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, planeDefiningHighest,
      planeCompactMatrix_apply, planeCircleRotation_matrix] <;>
      ring_nf <;> norm_num [Complex.I_sq]

/-- The diagonal symmetric tensor of the defining highest vector. -/
def planeSymmetricHighest (k : ℕ) : Sym[ℂ]^k (Fin 3 → ℂ) :=
  SymmetricPower.tprod ℂ (fun _ : Fin k ↦ planeDefiningHighest)

theorem planeSymmetricHighest_circle (k : ℕ)
    (R : Representation ℂ planeCompactGroup (Sym[ℂ]^k (Fin 3 → ℂ)))
    (hR : ∀ g (x : Fin k → (Fin 3 → ℂ)),
      R g (SymmetricPower.tprod ℂ x) =
        SymmetricPower.tprod ℂ (planeDefiningRepresentation g ∘ x))
    (t : ℝ) :
    R (planeCircleRotation t) (planeSymmetricHighest k) =
      (((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) ^ k) •
        planeSymmetricHighest k := by
  let c : ℂ := (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)
  rw [planeSymmetricHighest, hR]
  have hh : (planeDefiningRepresentation (planeCircleRotation t) ∘
      fun _ : Fin k ↦ planeDefiningHighest) = fun _ ↦ c • planeDefiningHighest := by
    funext i
    exact planeDefiningHighest_circle t
  rw [hh]
  simpa [c, Finset.prod_const] using
    (SymmetricPower.tprod ℂ (ι := Fin k) (M := Fin 3 → ℂ)).map_smul_univ
      (fun _ ↦ c) (fun _ ↦ planeDefiningHighest)

theorem planeSymmetricHighest_ne_zero (k : ℕ) : planeSymmetricHighest k ≠ 0 := by
  let φ : Module.Dual ℂ (Fin 3 → ℂ) := LinearMap.proj 0
  obtain ⟨P, hP, _⟩ := exists_symmetricPower_dual_pairing (V := Fin 3 → ℂ) k
  intro hz
  have h := hP (fun _ : Fin k ↦ φ) (fun _ : Fin k ↦ planeDefiningHighest)
  rw [← planeSymmetricHighest, hz, map_zero] at h
  have hφ : φ planeDefiningHighest = 1 := rfl
  simp only [hφ, Finset.prod_const, one_pow] at h
  have hs : (∑ _ : Equiv.Perm (Fin k), (1 : ℂ)) = (k.factorial : ℂ) := by
    simp [Finset.sum_const, Fintype.card_perm]
  rw [hs, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))] at h
  exact zero_ne_one h

end ClassicalFPP.SectionFour.RealPlane
