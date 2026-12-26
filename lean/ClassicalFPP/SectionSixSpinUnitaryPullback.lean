import ClassicalFPP.SectionSixRealSpinPolarization
import ClassicalFPP.SectionSixUnitaryGroups
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Identification of the polarization subgroup in the original real Spin group. -/

noncomputable section
open Module CliffordAlgebra Matrix Langlands.RealCoveringGroups
  Langlands.ClassicalAndExceptionalGroups
open scoped Classical
set_option maxRecDepth 2048
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem complexSpinPolarization_bijective (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) : Function.Bijective (complexSpinPolarization n d) := by
  have hdC (i : Fin n) : (d i : ℂ) ^ 2 = 1 := by exact_mod_cast hd i
  let inv : ((Fin n → ℂ) × (Fin n → ℂ)) → ((Fin n ⊕ Fin n) → ℂ) :=
    fun z ↦ Sum.elim (fun i ↦ (z.1 i + (d i : ℂ) * z.2 i) / 2)
      (fun i ↦ -Complex.I * (z.1 i - (d i : ℂ) * z.2 i) / 2)
  have hleft (x : (Fin n ⊕ Fin n) → ℂ) : inv (complexSpinPolarization n d x) = x := by
    funext p
    rcases p with i | i
    · change ((x (.inl i) + Complex.I * x (.inr i)) +
        (d i : ℂ) * ((d i : ℂ) * (x (.inl i) - Complex.I * x (.inr i)))) / 2 = x (.inl i)
      linear_combination ((x (.inl i) - Complex.I * x (.inr i)) / 2) * hdC i
    · change -Complex.I * ((x (.inl i) + Complex.I * x (.inr i)) -
        (d i : ℂ) * ((d i : ℂ) * (x (.inl i) - Complex.I * x (.inr i)))) / 2 = x (.inr i)
      linear_combination (Complex.I * (x (.inl i) - Complex.I * x (.inr i)) / 2) * hdC i -
        x (.inr i) * Complex.I_sq
  have hright (z : (Fin n → ℂ) × (Fin n → ℂ)) : complexSpinPolarization n d (inv z) = z := by
    apply Prod.ext <;> funext i
    · change (z.1 i + (d i : ℂ) * z.2 i) / 2 +
        Complex.I * (-Complex.I * (z.1 i - (d i : ℂ) * z.2 i) / 2) = z.1 i
      linear_combination (-(z.1 i - (d i : ℂ) * z.2 i) / 2) * Complex.I_sq
    · change (d i : ℂ) * ((z.1 i + (d i : ℂ) * z.2 i) / 2 -
        Complex.I * (-Complex.I * (z.1 i - (d i : ℂ) * z.2 i) / 2)) = z.2 i
      linear_combination z.2 i * hdC i +
        ((d i : ℂ) * (z.1 i - (d i : ℂ) * z.2 i) / 2) * Complex.I_sq
  exact ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩

def realSpinVectorMatrix (n : ℕ) (d : Fin n → ℝ) :
    spinGroup (realUnitarySpinForm n d) →* (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ˣ :=
  (Units.map LinearMap.toMatrixAlgEquiv'.toMonoidHom).comp
    (spinVectorAction (realUnitarySpinForm n d))

theorem realSpinPolarization_conjugation (n : ℕ) (d : Fin n → ℝ)
    (s : spinGroup (realUnitarySpinForm n d)) (x : (Fin n ⊕ Fin n) → ℂ) :
    (realSpinPolarizationUnits n d s : CliffordAlgebra (spinPolarizationForm n)) *
        CliffordAlgebra.ι (spinPolarizationForm n) (complexSpinPolarization n d x) *
          ((realSpinPolarizationUnits n d s)⁻¹ : (CliffordAlgebra (spinPolarizationForm n))ˣ) =
      CliffordAlgebra.ι (spinPolarizationForm n)
        (complexSpinPolarization n d (((realSpinVectorMatrix n d s :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).map (algebraMap ℝ ℂ)) *ᵥ x)) := by
  let U : CliffordAlgebra (spinPolarizationForm n) := realSpinPolarizationUnits n d s
  have hU : U = realSpinPolarizationClifford n d
      (s : CliffordAlgebra (realUnitarySpinForm n d)) := rfl
  let V : CliffordAlgebra (spinPolarizationForm n) :=
    ((realSpinPolarizationUnits n d s)⁻¹ : (CliffordAlgebra (spinPolarizationForm n))ˣ)
  have hV : V = realSpinPolarizationClifford n d
      ((s⁻¹ : spinGroup (realUnitarySpinForm n d)) : CliffordAlgebra (realUnitarySpinForm n d)) := by
    change (((realSpinPolarizationUnits n d s)⁻¹ : (CliffordAlgebra (spinPolarizationForm n))ˣ) :
      CliffordAlgebra (spinPolarizationForm n)) = (realSpinPolarizationUnits n d s⁻¹ :
        CliffordAlgebra (spinPolarizationForm n))
    rw [map_inv]
  let T : Module.End ℝ ((Fin n ⊕ Fin n) → ℝ) := spinVectorAction (realUnitarySpinForm n d) s
  let A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    (LinearMap.toMatrix' T).map (algebraMap ℝ ℂ)
  let f : ((Fin n ⊕ Fin n) → ℂ) →ₗ[ℂ] CliffordAlgebra (spinPolarizationForm n) :=
    (LinearMap.mulRight ℂ V).comp ((LinearMap.mulLeft ℂ U).comp
      ((CliffordAlgebra.ι (spinPolarizationForm n)).comp (complexSpinPolarization n d)))
  let g : ((Fin n ⊕ Fin n) → ℂ) →ₗ[ℂ] CliffordAlgebra (spinPolarizationForm n) :=
    ((CliffordAlgebra.ι (spinPolarizationForm n)).comp (complexSpinPolarization n d)).comp
      (Matrix.toLin' A)
  have hfg : f = g := by
    apply (Pi.basisFun ℂ (Fin n ⊕ Fin n)).ext
    intro j
    have h := congrArg (realSpinPolarizationClifford n d)
      (ι_spinVectorAction (realUnitarySpinForm n d) s (Pi.single j 1))
    rw [map_mul, map_mul, realSpinPolarizationClifford_ι,
      realSpinPolarizationClifford_ι] at h
    have hb : (fun p : Fin n ⊕ Fin n ↦ (((Pi.single j (1 : ℝ) : (Fin n ⊕ Fin n) → ℝ) p) : ℂ)) =
        Pi.basisFun ℂ (Fin n ⊕ Fin n) j := by
      funext p
      by_cases hp : p = j <;> simp [Pi.basisFun_apply, Pi.single_apply, hp]
    have hA : A *ᵥ (Pi.basisFun ℂ (Fin n ⊕ Fin n) j) =
        fun p ↦ (T (Pi.single j 1) p : ℂ) := by
      funext p
      simp [A, Pi.basisFun_apply, LinearMap.toMatrix'_apply]
    change U * CliffordAlgebra.ι (spinPolarizationForm n)
        (complexSpinPolarization n d (Pi.basisFun ℂ (Fin n ⊕ Fin n) j)) * V =
      CliffordAlgebra.ι (spinPolarizationForm n) (complexSpinPolarization n d (A *ᵥ _))
    rw [hA]
    rw [hU, hV]
    simpa only [hb, T] using h.symm
  exact congrArg (fun F : ((Fin n ⊕ Fin n) → ℂ) →ₗ[ℂ] CliffordAlgebra (spinPolarizationForm n) ↦ F x) hfg

private theorem polarization_creation_eq_zero_iff (n : ℕ) (d : Fin n → ℝ)
    (x : (Fin n ⊕ Fin n) → ℂ) :
    (complexSpinPolarization n d x).1 = 0 ↔ ∀ i, x (.inl i) + Complex.I * x (.inr i) = 0 := by
  exact funext_iff

theorem realMatrix_preserves_spin_polarization_iff (n : ℕ) (d : Fin n → ℝ)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    (∀ x : (Fin n ⊕ Fin n) → ℂ, (complexSpinPolarization n d x).1 = 0 →
      (complexSpinPolarization n d ((M.map (algebraMap ℝ ℂ)) *ᵥ x)).1 = 0) ↔
      Commute M (Matrix.J (Fin n) ℝ) := by
  constructor
  · intro h
    have hblocks (i j : Fin n) :
        M (.inl i) (.inl j) = M (.inr i) (.inr j) ∧
        M (.inl i) (.inr j) = -M (.inr i) (.inl j) := by
      let x : (Fin n ⊕ Fin n) → ℂ := Pi.single (.inl j) 1 + Complex.I • Pi.single (.inr j) 1
      have hx : (complexSpinPolarization n d x).1 = 0 := by
        funext k
        by_cases hk : k = j <;> simp [complexSpinPolarization, x, Pi.single_apply, hk]
      have he := congrFun (h x hx) i
      have hz : (M (.inl i) (.inl j) : ℂ) + Complex.I * (M (.inl i) (.inr j) : ℂ) +
          Complex.I * ((M (.inr i) (.inl j) : ℂ) + Complex.I * (M (.inr i) (.inr j) : ℂ)) = 0 := by
        simpa [complexSpinPolarization, x, Matrix.mulVec_add, Matrix.mulVec_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using he
      have hr := congrArg Complex.re hz
      have hi := congrArg Complex.im hz
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
        zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero, zero_sub,
        Complex.zero_re, Complex.zero_im] at hr hi
      constructor <;> linarith
    change M * Matrix.J (Fin n) ℝ = Matrix.J (Fin n) ℝ * M
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
    conv_rhs => rw [← Matrix.fromBlocks_toBlocks M]
    simp only [Matrix.J, Matrix.fromBlocks_multiply, mul_zero, zero_mul, mul_one, one_mul,
      Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero]
    ext (i | i) (j | j)
    · exact (hblocks i j).2
    · exact congrArg Neg.neg (hblocks i j).1
    · exact (hblocks i j).1.symm
    · exact (hblocks i j).2.symm
  · intro hM x hx
    obtain ⟨X, hX⟩ := exists_realification_of_commute_J M hM
    subst M
    rw [polarization_creation_eq_zero_iff] at hx ⊢
    intro i
    change (∑ j, ((complexMatrixRealification X (.inl i) j : ℝ) : ℂ) * x j) +
      Complex.I * (∑ j, ((complexMatrixRealification X (.inr i) j : ℝ) : ℂ) * x j) = 0
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro j _
    change (X i j).re * x (.inl j) + (-(X i j).im : ℝ) * x (.inr j) +
      Complex.I * ((X i j).im * x (.inl j) + (X i j).re * x (.inr j)) = 0
    push_cast
    linear_combination ((X i j).re + Complex.I * (X i j).im) * hx j -
      ((X i j).im * x (.inr j)) * Complex.I_sq

/-- The inverse image of complex-linear orthogonal transformations under
the original real Spin vector action. -/
def realSpinUnitaryPullback (n : ℕ) (d : Fin n → ℝ) :
    Subgroup (spinGroup (realUnitarySpinForm n d)) :=
  (unitsCentralizer (Matrix.J (Fin n) ℝ)).comap (realSpinVectorMatrix n d)

theorem realSpinPolarizationNormalizer_mem_iff (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) (s : spinGroup (realUnitarySpinForm n d)) :
    s ∈ realSpinPolarizationNormalizer n d ↔
      Commute (realSpinVectorMatrix n d s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
        (Matrix.J (Fin n) ℝ) := by
  constructor
  · intro hs
    change realSpinPolarizationUnits n d s ∈ cliffordAnnihilatorNormalizer n at hs
    apply (realMatrix_preserves_spin_polarization_iff n d _).mp
    intro x hx
    have hφ : complexSpinPolarization n d x = (0, (complexSpinPolarization n d x).2) :=
      Prod.ext hx rfl
    obtain ⟨w, hw⟩ := hs.2 (complexSpinPolarization n d x).2
    have hw' :
        (realSpinPolarizationUnits n d s : CliffordAlgebra (spinPolarizationForm n)) *
          CliffordAlgebra.ι (spinPolarizationForm n) (0, (complexSpinPolarization n d x).2) *
            ((realSpinPolarizationUnits n d s)⁻¹ : (CliffordAlgebra (spinPolarizationForm n))ˣ) =
          CliffordAlgebra.ι (spinPolarizationForm n) (0, w) := by
      simpa only [inv_inv] using hw
    rw [← hφ, realSpinPolarization_conjugation] at hw'
    exact congrArg Prod.fst ((clifford_ι_injective_over_field (spinPolarizationForm n)) hw')
  · intro hs
    have hforward (t : spinGroup (realUnitarySpinForm n d))
        (ht : Commute (realSpinVectorMatrix n d t : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
          (Matrix.J (Fin n) ℝ)) (w : Fin n → ℂ) :
        ∃ v : Fin n → ℂ,
          (realSpinPolarizationUnits n d t : CliffordAlgebra (spinPolarizationForm n)) *
              CliffordAlgebra.ι (spinPolarizationForm n) (0, w) *
                ((realSpinPolarizationUnits n d t)⁻¹ : (CliffordAlgebra (spinPolarizationForm n))ˣ) =
            CliffordAlgebra.ι (spinPolarizationForm n) (0, v) := by
      obtain ⟨x, hx⟩ := (complexSpinPolarization_bijective n d hd).2 (0, w)
      have hx0 : (complexSpinPolarization n d x).1 = 0 := congrArg Prod.fst hx
      have hy := (realMatrix_preserves_spin_polarization_iff n d _).mpr ht x hx0
      refine ⟨(complexSpinPolarization n d (((realSpinVectorMatrix n d t :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).map (algebraMap ℝ ℂ)) *ᵥ x)).2, ?_⟩
      rw [← hx, realSpinPolarization_conjugation]
      congr 1
      exact Prod.ext hy rfl
    have hsi : Commute (realSpinVectorMatrix n d s⁻¹ :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (Matrix.J (Fin n) ℝ) := by
      simpa only [map_inv] using hs.units_inv_left
    change realSpinPolarizationUnits n d s ∈ cliffordAnnihilatorNormalizer n
    constructor
    · intro w
      simpa only [map_inv, inv_inv] using hforward s⁻¹ hsi w
    · intro w
      simpa only [inv_inv] using hforward s hs w

theorem realSpinPolarizationNormalizer_eq_unitaryPullback (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) :
    realSpinPolarizationNormalizer n d = realSpinUnitaryPullback n d := by
  apply Subgroup.ext
  intro s
  exact realSpinPolarizationNormalizer_mem_iff n d hd s

/-- The exterior vacuum character on the original real unitary Spin pullback. -/
def realSpinUnitaryVacuumCharacter (n : ℕ) (d : Fin n → ℝ) (hd : ∀ i, d i ^ 2 = 1) :
    realSpinUnitaryPullback n d →* ℂˣ :=
  (realSpinVacuumCharacter n d).comp
    (Subgroup.inclusion (realSpinPolarizationNormalizer_eq_unitaryPullback n d hd).symm.le)

theorem realSpinUnitaryVacuumCharacter_scalar_neg_one (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) (s : realSpinUnitaryPullback n d)
    (hs : ((s : spinGroup (realUnitarySpinForm n d)) : CliffordAlgebra (realUnitarySpinForm n d)) = -1) :
    (realSpinUnitaryVacuumCharacter n d hd s : ℂ) = -1 := by
  exact realSpinVacuumCharacter_scalar_neg_one n d _ hs

private theorem realUnitarySpinForm_toMatrix (n : ℕ) (d : Fin n → ℝ) :
    QuadraticForm.toMatrix' (realUnitarySpinForm n d) = Matrix.diagonal (Sum.elim d d) := by
  let B : LinearMap.BilinForm ℝ ((Fin n ⊕ Fin n) → ℝ) :=
    Matrix.toLinearMap₂' ℝ (Matrix.diagonal (Sum.elim d d))
  have hB (x y : (Fin n ⊕ Fin n) → ℝ) :
      B x y = ∑ i, Sum.elim d d i * (x i * y i) := by
    change Matrix.toLinearMap₂' ℝ (Matrix.diagonal (Sum.elim d d)) x y = _
    rw [Matrix.toLinearMap₂'_apply']
    simp only [dotProduct, Matrix.mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hQ : B.toQuadraticMap = realUnitarySpinForm n d := by
    ext x
    rw [LinearMap.BilinMap.toQuadraticMap_apply, hB]
    simp only [realUnitarySpinForm, QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
  have hass : (realUnitarySpinForm n d).associated = B := by
    rw [← hQ]
    apply QuadraticMap.associated_left_inverse
    intro x y
    rw [hB, hB]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change LinearMap.toMatrix₂' ℝ (realUnitarySpinForm n d).associated = _
  rw [hass]
  exact LinearMap.toMatrix'_toLinearMap₂' _

theorem realSpinVectorMatrix_preserves_form (n : ℕ) (d : Fin n → ℝ)
    (s : spinGroup (realUnitarySpinForm n d)) :
    (realSpinVectorMatrix n d s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ᵀ *
        doubledRealForm (Matrix.diagonal d) *
          (realSpinVectorMatrix n d s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) =
      doubledRealForm (Matrix.diagonal d) := by
  have hQ : (realUnitarySpinForm n d).comp
      (spinVectorAction (realUnitarySpinForm n d) s : Module.End ℝ ((Fin n ⊕ Fin n) → ℝ)) =
        realUnitarySpinForm n d := by
    ext x
    exact spinVectorAction_preserves (realUnitarySpinForm n d) s x
  have h := congrArg QuadraticForm.toMatrix' hQ
  rw [QuadraticForm.toMatrix'_comp, realUnitarySpinForm_toMatrix] at h
  have hD : Matrix.diagonal (Sum.elim d d) = doubledRealForm (Matrix.diagonal d) := by
    ext (i | i) (j | j) <;> simp [doubledRealForm, Matrix.diagonal_apply]
  rw [hD] at h
  exact h

/-- The original Spin vector action, regarded as a homomorphism to the
ordinary indefinite unitary group, with its actual defining representation. -/
def realSpinUnitaryProjection (n : ℕ) (d : Fin n → ℝ) :
    realSpinUnitaryPullback n d →* unitarySignatureGroup (Matrix.diagonal d) :=
  (Subgroup.inclusion (show unitaryWeightedGroup (Matrix.diagonal d) (fun _ ↦ 1) ≤
      unitarySignatureGroup (Matrix.diagonal d) from inf_le_left)).comp
    ((unitaryWeightedGroupEquiv (Matrix.diagonal d) (fun _ ↦ 1) (fun _ ↦ by norm_num)).symm.toMonoidHom.comp
      { toFun s := ⟨realSpinVectorMatrix n d s.val, realSpinVectorMatrix_preserves_form n d s.val,
          by
            have h := s.property
            change Commute (realSpinVectorMatrix n d s.val :
              Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (Matrix.J (Fin n) ℝ) at h
            change Commute (realSpinVectorMatrix n d s.val :
              Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (weightedRotation (fun _ ↦ 1))
            simpa only [weightedRotation, Matrix.diagonal_one, Matrix.J] using h⟩
        map_one' := Subtype.ext (map_one (realSpinVectorMatrix n d))
        map_mul' s t := Subtype.ext (map_mul (realSpinVectorMatrix n d) s.val t.val) })

theorem realSpinUnitaryProjection_realification (n : ℕ) (d : Fin n → ℝ)
    (s : realSpinUnitaryPullback n d) :
    complexMatrixRealification ((realSpinUnitaryProjection n d s).val : Matrix (Fin n) (Fin n) ℂ) =
      (realSpinVectorMatrix n d s.val : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
  let e := unitaryWeightedGroupEquiv (Matrix.diagonal d) (fun _ ↦ 1) (fun _ ↦ by norm_num)
  let g : orthogonalWeightedGroup (Matrix.diagonal d) (fun _ ↦ 1) :=
    ⟨realSpinVectorMatrix n d s.val, realSpinVectorMatrix_preserves_form n d s.val,
      by
        have h := s.property
        change Commute (realSpinVectorMatrix n d s.val :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (Matrix.J (Fin n) ℝ) at h
        change Commute (realSpinVectorMatrix n d s.val :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (weightedRotation (fun _ ↦ 1))
        simpa only [weightedRotation, Matrix.diagonal_one, Matrix.J] using h⟩
  have h := unitaryWeightedGroupEquiv_apply (Matrix.diagonal d) (fun _ ↦ 1)
    (fun _ ↦ by norm_num) (e.symm g)
  rw [show unitaryWeightedGroupEquiv (Matrix.diagonal d) (fun _ ↦ 1)
      (fun _ ↦ by norm_num) (e.symm g) = g from e.apply_symm_apply g] at h
  exact h.symm

end ClassicalFPP.SectionSix
