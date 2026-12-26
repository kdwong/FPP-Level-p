import ClassicalFPP.SectionSixSpinVacuumTopDuality

/-! Reality of the explicit Clifford lift over the original unitary group. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped Classical
set_option maxRecDepth 2048
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

private theorem unitarySignature_contraction (n : ℕ) (d : Fin n → ℝ)
    (A : unitarySignatureGroup (Matrix.diagonal d)) (v : Fin n → ℂ) :
    spinPolarizationContraction n
        (fun i ↦ (d i : ℂ) * starRingEnd ℂ ((A.val : Matrix (Fin n) (Fin n) ℂ).mulVec v i)) =
      (spinPolarizationContraction n (fun i ↦ (d i : ℂ) * starRingEnd ℂ (v i))).comp
        (Matrix.toLin' (A.val⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val) := by
  let D : Matrix (Fin n) (Fin n) ℂ := (Matrix.diagonal d).map (algebraMap ℝ ℂ)
  have hp : star (A.val : Matrix (Fin n) (Fin n) ℂ) * D * (A.val : Matrix (Fin n) (Fin n) ℂ) = D :=
    A.property
  have hD := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ ↦ B * (A.val⁻¹).val) hp
  simp only [mul_assoc, Units.mul_inv, mul_one] at hD
  have hij (i j : Fin n) :
      starRingEnd ℂ ((A.val : Matrix (Fin n) (Fin n) ℂ) j i) * (d j : ℂ) =
        (d i : ℂ) * ((A.val⁻¹).val i j) := by
    have h := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ ↦ B i j) hD
    simpa [D, Matrix.diagonal_map, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.star_eq_conjTranspose] using h
  apply (Pi.basisFun ℂ (Fin n)).ext
  intro j
  change spinPolarizationContraction n
      (fun i ↦ (d i : ℂ) * starRingEnd ℂ ((A.val : Matrix (Fin n) (Fin n) ℂ).mulVec v i))
        (Pi.basisFun ℂ (Fin n) j) =
      spinPolarizationContraction n (fun i ↦ (d i : ℂ) * starRingEnd ℂ (v i))
        (Matrix.mulVec (A.val⁻¹).val (Pi.basisFun ℂ (Fin n) j))
  simp only [spinPolarizationContraction_apply]
  simp only [Pi.basisFun_apply, Matrix.mulVec_single, mul_one, Pi.single_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  change (d j : ℂ) * starRingEnd ℂ (∑ i, (A.val : Matrix (Fin n) (Fin n) ℂ) j i * v i) = _
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  calc
    _ = (starRingEnd ℂ ((A.val : Matrix (Fin n) (Fin n) ℂ) j i) * (d j : ℂ)) * starRingEnd ℂ (v i) := by ring
    _ = _ := by
      rw [hij]
      simp only [MulOpposite.op_one, one_smul]
      change (d i : ℂ) * (A.val⁻¹).val i j * starRingEnd ℂ (v i) =
        (d i : ℂ) * starRingEnd ℂ (v i) * (A.val⁻¹).val i j
      ring

private theorem unitarySignature_root_conj (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) (A : unitarySignatureGroup (Matrix.diagonal d)) (z : ℂˣ)
    (hz : (z : ℂ) ^ 2 = (A.val : Matrix (Fin n) (Fin n) ℂ).det) :
    starRingEnd ℂ (z : ℂ) = (z : ℂ)⁻¹ := by
  have hD : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _ hi
    have h := hd i
    rw [hi] at h
    norm_num at h
  have hdet := unitary_signature_det_normSq (Matrix.diagonal d) hD A
  have h := congrArg Complex.normSq hz
  rw [map_pow, hdet] at h
  have hn := Complex.normSq_nonneg (z : ℂ)
  have hz1 : Complex.normSq (z : ℂ) = 1 := by nlinarith
  apply mul_right_cancel₀ (Units.ne_zero z)
  rw [inv_mul_cancel₀ (Units.ne_zero z)]
  rw [mul_comm, Complex.mul_conj, hz1]
  norm_num

/-- The explicit determinant-square-root Clifford unit is fixed by the
original real structure for every matrix in the actual unitary group. -/
theorem polarizedCliffordLift_unitary_real (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) (A : unitarySignatureGroup (Matrix.diagonal d)) (z : ℂˣ)
    (hz : (z : ℂ) ^ 2 = (A.val : Matrix (Fin n) (Fin n) ℂ).det) :
    spinPolarizationRealStructure n d hd
      (polarizedCliffordLift n A.val z : CliffordAlgebra (spinPolarizationForm n)) =
        (polarizedCliffordLift n A.val z : CliffordAlgebra (spinPolarizationForm n)) := by
  let τ := spinPolarizationRealStructure n d hd
  let s := (polarizedCliffordLift n A.val z : CliffordAlgebra (spinPolarizationForm n))
  let F := spinPolarizationCliffordAction n
  have hdouble (v : Fin n → ℂ) :
      (fun i ↦ (d i : ℂ) * starRingEnd ℂ ((d i : ℂ) * starRingEnd ℂ (v i))) = v := by
    funext i
    simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
    have hi : (d i : ℂ) ^ 2 = 1 := by exact_mod_cast hd i
    calc
      _ = (d i : ℂ) ^ 2 * v i := by ring
      _ = _ := by rw [hi, one_mul]
  have hcreation (v : Fin n → ℂ) :
      τ s * CliffordAlgebra.ι (spinPolarizationForm n) (v, 0) =
        CliffordAlgebra.ι (spinPolarizationForm n)
          ((A.val : Matrix (Fin n) (Fin n) ℂ).mulVec v, 0) * τ s := by
    have h := congrArg τ (polarizedCliffordLift_annihilator n A.val z
      (fun i ↦ (d i : ℂ) * starRingEnd ℂ (v i))
      (fun i ↦ (d i : ℂ) * starRingEnd ℂ ((A.val : Matrix (Fin n) (Fin n) ℂ).mulVec v i))
      (unitarySignature_contraction n d A v))
    simp only [τ, s] at h
    rw [map_mul, map_mul, spinPolarizationRealStructure_vector,
      spinPolarizationRealStructure_vector] at h
    simpa only [τ, s, Pi.zero_apply, map_zero, mul_zero, hdouble,
      show (fun _ : Fin n ↦ (0 : ℂ)) = (0 : Fin n → ℂ) from rfl] using h
  have hvac : F (τ s) 1 = (z : ℂ)⁻¹ • (1 : ExteriorAlgebra ℂ (Fin n → ℂ)) := by
    rw [polarizedCliffordLift_realStructure_vacuum n d hd A.val z hz,
      unitarySignature_root_conj n d hd A z hz]
  have hall (x : ExteriorAlgebra ℂ (Fin n → ℂ)) :
      F (τ s) x = (z : ℂ)⁻¹ • ExteriorAlgebra.map (Matrix.toLin' A.val.val) x := by
    induction x using CliffordAlgebra.left_induction with
    | algebraMap c =>
        rw [Algebra.algebraMap_eq_smul_one, map_smul, hvac, map_smul, map_one]
        exact smul_comm c (z : ℂ)⁻¹ 1
    | add x y hx hy => rw [map_add, hx, hy, map_add, smul_add]
    | ι_mul x v hx =>
        have h := congrArg (fun a ↦ F a x) (hcreation v)
        simp only [F, map_mul, Module.End.mul_apply, spinPolarizationCliffordAction_creation,
          LinearMap.mulLeft_apply] at h
        rw [h, hx, map_mul, ExteriorAlgebra.map_apply_ι, mul_smul_comm]
        rfl
  apply (spinPolarizationCliffordEquiv n).injective
  simp only [spinPolarizationCliffordEquiv_apply]
  apply LinearMap.ext
  intro x
  exact (hall x).trans (polarizedCliffordLift_action n A.val z x).symm

/-- The unitary determinant-square-root lift lies in the image of the
original real Clifford algebra, rather than only in its complexification. -/
theorem exists_real_unitary_clifford_lift (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) (A : unitarySignatureGroup (Matrix.diagonal d)) (z : ℂˣ)
    (hz : (z : ℂ) ^ 2 = (A.val : Matrix (Fin n) (Fin n) ℂ).det) :
    ∃ a : CliffordAlgebra (realUnitarySpinForm n d),
      realSpinPolarizationClifford n d a =
        (polarizedCliffordLift n A.val z : CliffordAlgebra (spinPolarizationForm n)) :=
  (spinPolarizationRealStructure_fixed_iff n d hd _).mp
    (polarizedCliffordLift_unitary_real n d hd A z hz)

end ClassicalFPP.SectionSix
