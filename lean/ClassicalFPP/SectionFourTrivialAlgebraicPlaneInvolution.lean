import ClassicalFPP.SectionFourPlaneDiscreteRationalModule

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Negative transpose on the traceless plane algebra. -/
def planeCartanTranspose : planeLie ≃ₗ[ℂ] planeLie where
  toFun X := ⟨-X.val.transpose, by
    change Matrix.trace (-X.val.transpose) = 0
    have h := X.property
    change X.val.trace = 0 at h
    rwa [Matrix.trace_neg, Matrix.trace_transpose, neg_eq_zero]⟩
  invFun X := ⟨-X.val.transpose, by
    change Matrix.trace (-X.val.transpose) = 0
    have h := X.property
    change X.val.trace = 0 at h
    rwa [Matrix.trace_neg, Matrix.trace_transpose, neg_eq_zero]⟩
  left_inv X := by apply Subtype.ext; simp
  right_inv X := by apply Subtype.ext; simp
  map_add' X Y := by apply Subtype.ext; simp [add_comm]
  map_smul' c X := by apply Subtype.ext; simp

@[simp] theorem planeCartanTranspose_val (X : planeLie) :
    (planeCartanTranspose X).val = -X.val.transpose := rfl

@[simp] theorem planeCartanTranspose_involutive (X : planeLie) :
    planeCartanTranspose (planeCartanTranspose X) = X :=
  planeCartanTranspose.symm_apply_apply X

@[simp] theorem planeCartanTranspose_H : planeCartanTranspose planeH = planeH := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeH]

@[simp] theorem planeCartanTranspose_E : planeCartanTranspose planeE = -planeE := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [planeE]

@[simp] theorem planeCartanTranspose_F : planeCartanTranspose planeF = -planeF := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [planeF]

theorem planeTracelessProjection_cartanTranspose (X : Matrix (Fin 2) (Fin 2) ℂ) :
    planeTracelessProjection (-X.transpose) = planeCartanTranspose (planeTracelessProjection X) := by
  apply Subtype.ext
  rw [planeCartanTranspose_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeTracelessProjection] <;> ring

/-- The Cartan involution is implemented on both discrete weight strings
by multiplication by $(-1)^j$ at distance $j$ from the lowest weight. -/
def planeDiscreteCartanSign : Module.End ℂ planeDiscreteCarrier :=
  Finsupp.linearCombination ℂ fun i ↦ (-1 : ℂ) ^ i.2 • planeDiscreteBasis i.1 i.2

@[simp] theorem planeDiscreteCartanSign_basis (s : Bool) (j : ℕ) :
    planeDiscreteCartanSign (planeDiscreteBasis s j) =
      (-1 : ℂ) ^ j • planeDiscreteBasis s j := by
  simp [planeDiscreteCartanSign, planeDiscreteBasis]

private theorem planeDiscreteCartanSign_square :
    planeDiscreteCartanSign.comp planeDiscreteCartanSign = LinearMap.id := by
  apply Finsupp.lhom_ext
  rintro ⟨s, j⟩ a
  rw [← Finsupp.smul_single_one (s, j) a, map_smul, map_smul]
  change a • planeDiscreteCartanSign (planeDiscreteCartanSign (planeDiscreteBasis s j)) =
    a • planeDiscreteBasis s j
  rw [planeDiscreteCartanSign_basis, map_smul, planeDiscreteCartanSign_basis]
  simp only [smul_smul]
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one]

def planeDiscreteCartanEquiv : planeDiscreteCarrier ≃ₗ[ℂ] planeDiscreteCarrier :=
  LinearEquiv.ofInvolutive planeDiscreteCartanSign fun v ↦
    DFunLike.congr_fun planeDiscreteCartanSign_square v

theorem planeDiscreteCartanEquiv_coact (k : ℕ) :
    (planeDiscreteRationalCompactCoact k).comp planeDiscreteCartanEquiv.toLinearMap =
      (planeDiscreteCartanEquiv.toLinearMap.rTensor planeOrthogonalCoordinateAlgebra).comp
        (planeDiscreteRationalCompactCoact k) := by
  change (planeDiscreteRationalCompactCoact k).comp planeDiscreteCartanSign =
    (planeDiscreteCartanSign.rTensor _).comp (planeDiscreteRationalCompactCoact k)
  apply Finsupp.lhom_ext
  rintro ⟨s, j⟩ a
  rw [← Finsupp.smul_single_one (s, j) a, map_smul, map_smul]
  change a • planeDiscreteRationalCompactCoact k
      (planeDiscreteCartanSign (planeDiscreteBasis s j)) =
    a • planeDiscreteCartanSign.rTensor _ (planeDiscreteRationalCompactCoact k (planeDiscreteBasis s j))
  rw [planeDiscreteCartanSign_basis, map_smul, planeDiscreteRationalCompactCoact_basis, map_sum,
    Finset.smul_sum]
  simp only [LinearMap.rTensor_tmul, planeDiscreteCartanSign_basis, TensorProduct.smul_tmul']

private theorem planeDiscreteCartanSign_ladder (k : ℕ) :
    planeDiscreteCartanSign.comp (planeDiscreteE k) =
        -(planeDiscreteE k).comp planeDiscreteCartanSign ∧
    planeDiscreteCartanSign.comp (planeDiscreteF k) =
        -(planeDiscreteF k).comp planeDiscreteCartanSign ∧
    planeDiscreteCartanSign.comp (planeDiscreteH k) =
        (planeDiscreteH k).comp planeDiscreteCartanSign := by
  have flip (j : ℕ) : (-1 : ℂ) ^ (j + 1) = -((-1 : ℂ) ^ j) := by
    rw [pow_succ, mul_neg, mul_one]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply Finsupp.lhom_ext
    rintro ⟨s, j⟩ a
    rw [← Finsupp.smul_single_one (s, j) a, map_smul, map_smul,
      show Finsupp.single (s, j) (1 : ℂ) = planeDiscreteBasis s j from rfl]
    apply congrArg (fun x : planeDiscreteCarrier ↦ a • x)
    simp only [LinearMap.comp_apply, LinearMap.neg_apply]
  · cases s <;> cases j <;>
      simp [planeDiscreteCartanSign_basis, flip, smul_smul, neg_smul] <;> ring_nf
  · cases s <;> cases j <;>
      simp [planeDiscreteCartanSign_basis, flip, smul_smul, neg_smul] <;> ring_nf
  · simp only [planeDiscreteH_basis, planeDiscreteCartanSign_basis, map_smul, smul_smul]
    rw [mul_comm]

theorem planeDiscreteCartanEquiv_lie (k : ℕ) (X : planeLie) (v : planeDiscreteCarrier) :
    planeDiscreteCartanEquiv (planeDiscreteLieAction k X v) =
      planeDiscreteLieAction k (planeCartanTranspose X) (planeDiscreteCartanEquiv v) := by
  let b := TauCeti.basisOfIsSl2Triple plane_sl2 plane_sl2_spans
  let left := (LinearMap.llcomp ℂ _ _ _ planeDiscreteCartanSign).comp (planeDiscreteLieAction k).toLinearMap
  let right := (LinearMap.llcomp ℂ _ _ _).flip planeDiscreteCartanSign ∘ₗ
    (planeDiscreteLieAction k).toLinearMap ∘ₗ planeCartanTranspose.toLinearMap
  have h : left = right := by
    apply b.ext
    intro i
    obtain ⟨hE, hF, hH⟩ := planeDiscreteCartanSign_ladder k
    fin_cases i
    · change left (b (0 : Fin 3)) = right (b (0 : Fin 3))
      rw [show b (0 : Fin 3) = planeE from TauCeti.basisOfIsSl2Triple_zero plane_sl2 plane_sl2_spans]
      change planeDiscreteCartanSign.comp (planeDiscreteLieAction k planeE) =
        (planeDiscreteLieAction k (planeCartanTranspose planeE)).comp planeDiscreteCartanSign
      simpa only [planeCartanTranspose_E, map_neg, planeDiscreteLieAction_E,
        LinearMap.neg_comp] using hE
    · change left (b (1 : Fin 3)) = right (b (1 : Fin 3))
      rw [show b (1 : Fin 3) = planeF from TauCeti.basisOfIsSl2Triple_one plane_sl2 plane_sl2_spans]
      change planeDiscreteCartanSign.comp (planeDiscreteLieAction k planeF) =
        (planeDiscreteLieAction k (planeCartanTranspose planeF)).comp planeDiscreteCartanSign
      simpa only [planeCartanTranspose_F, map_neg, planeDiscreteLieAction_F,
        LinearMap.neg_comp] using hF
    · change left (b (2 : Fin 3)) = right (b (2 : Fin 3))
      rw [show b (2 : Fin 3) = planeH from TauCeti.basisOfIsSl2Triple_two plane_sl2 plane_sl2_spans]
      change planeDiscreteCartanSign.comp (planeDiscreteLieAction k planeH) =
        (planeDiscreteLieAction k (planeCartanTranspose planeH)).comp planeDiscreteCartanSign
      simpa only [planeCartanTranspose_H, planeDiscreteLieAction_H] using hH
  exact DFunLike.congr_fun (DFunLike.congr_fun h X) v

end ClassicalFPP.SectionFour.RealPlane
