import ClassicalFPP.SectionFourCentralCompactProjection
import ClassicalFPP.SectionFourOriginalFullRoots

/-! Reality of the ordinary roots on the chosen real split grading. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

private def regularWeights : Fin n ⊕ Fin n → ℂ :=
  Sum.elim (fun i ↦ (centralRegularSplitCoefficient s hs i : ℂ))
    (fun i ↦ -(centralRegularSplitCoefficient s hs i : ℂ))

private theorem regularWeights_real (p q : Fin n ⊕ Fin n) :
    (regularWeights s hs p - regularWeights s hs q).im = 0 := by
  rcases p with p | p <;> rcases q with q | q <;>
    simp [regularWeights]

private def regularCartanElement : centralCommonCartan s hs :=
  ⟨centralRegularComplexSplit s hs,
    centralRealSplit_mem_commonCartan s hs (centralRegularSplitFunction s hs)⟩

private theorem regularCartan_coordinates :
    (centralCommonCoordinates s hs (regularCartanElement s hs).val).val =
      Matrix.diagonal (regularWeights s hs) := by
  change (centralCommonCoordinates s hs ((1 : ℂ) ⊗ₜ[ℝ]
    centralRealSplitLinear s hs (centralRegularSplitFunction s hs))).val = _
  rw [centralCommonCoordinates_realSplit]
  simp only [Matrix.diagonal_neg, Matrix.fromBlocks_diagonal]
  rfl

private theorem regularCartan_bracket_entry
    (X : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)
    (p q : Fin n ⊕ Fin n) :
    (centralCommonCoordinates s hs ⁅(regularCartanElement s hs).val, X⁆).val p q =
      (regularWeights s hs p - regularWeights s hs q) *
        (centralCommonCoordinates s hs X).val p q := by
  let C := centralCommonCoordinates s hs
  rw [C.map_lie]
  change ((C (regularCartanElement s hs).val).val * (C X).val -
    (C X).val * (C (regularCartanElement s hs).val).val) p q = _
  rw [regularCartan_coordinates, Matrix.sub_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

private theorem regularCartan_iterate_entry (t : ℂ)
    (X : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)
    (p q : Fin n ⊕ Fin n) (m : ℕ) :
    (centralCommonCoordinates s hs
      (((LieModule.toEnd ℂ (centralCommonCartan s hs)
        (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)
        (regularCartanElement s hs) - t • 1) ^ m) X)).val p q =
      (regularWeights s hs p - regularWeights s hs q - t) ^ m *
        (centralCommonCoordinates s hs X).val p q := by
  let C := centralCommonCoordinates s hs
  let T : Module.End ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
    LieModule.toEnd ℂ (centralCommonCartan s hs)
      (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)
      (regularCartanElement s hs) - t • 1
  change (C ((T ^ m) X)).val p q = _
  induction m with
  | zero => simp [C]
  | succ m ih =>
      rw [pow_succ', Module.End.mul_apply]
      change (C (⁅(regularCartanElement s hs).val, (T ^ m) X⁆ -
        t • (T ^ m) X)).val p q = _
      rw [map_sub, map_smul]
      change (C ⁅(regularCartanElement s hs).val, (T ^ m) X⁆).val p q -
        t * (C ((T ^ m) X)).val p q = _
      rw [regularCartan_bracket_entry, ih, pow_succ']
      ring

/-- Every ordinary root has real value on the chosen regular real split
element of the actual mixed Cartan. -/
theorem centralOrdinaryRoot_regular_real
    (beta : (centralCommonCartan s hs).root) :
    (beta.1 (regularCartanElement s hs)).im = 0 := by
  let χ : (centralCommonCartan s hs) → ℂ := beta.1
  have hnb : genWeightSpace
      (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) χ ≠ ⊥ :=
    beta.1.genWeightSpace_ne_bot
  obtain ⟨X, hX, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show (genWeightSpace
      (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) χ).toSubmodule ≠ ⊥ from
      fun he ↦ hnb (LieSubmodule.toSubmodule_injective he))
  let C := centralCommonCoordinates s hs
  have hx' : (C X).val ≠ 0 := by
    intro he
    have hzero : C X = 0 := Subtype.ext he
    exact hx (C.injective (hzero.trans (map_zero C).symm))
  obtain ⟨p, q, hpq⟩ : ∃ p q, (C X).val p q ≠ 0 := by
    by_contra! he
    exact hx' (Matrix.ext fun p q ↦ he p q)
  obtain ⟨m, hm⟩ := (mem_genWeightSpace
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) χ X).mp hX
      (regularCartanElement s hs)
  have he := congrArg (fun Y : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ ↦
    (C Y).val p q) hm
  rw [regularCartan_iterate_entry, map_zero] at he
  change (_ ^ m) * (C X).val p q = 0 at he
  have hval : χ (regularCartanElement s hs) =
      regularWeights s hs p - regularWeights s hs q :=
    (sub_eq_zero.mp (eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp he).resolve_right hpq))).symm
  change (χ (regularCartanElement s hs)).im = 0
  rw [hval]
  exact regularWeights_real s hs p q

/-- The precise ordinary-root reality condition in the SR–V Cartan
geometry, for the chosen regular element. -/
theorem centralOrdinaryRoots_real_on_regularSplit
    (beta : (centralCommonCartan s hs).root)
    (H : centralCommonCartan s hs)
    (hH : H.val = (1 : ℂ) ⊗ₜ[ℝ] centralRegularRealSplit s hs) :
    (beta.1 H).im = 0 := by
  have hEq : H = regularCartanElement s hs := Subtype.ext hH
  rw [hEq]
  exact centralOrdinaryRoot_regular_real s hs beta

end ClassicalFPP.SectionFour
