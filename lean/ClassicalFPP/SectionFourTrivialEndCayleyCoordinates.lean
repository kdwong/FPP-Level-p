import ClassicalFPP.SectionFourTrivialEndNativeRadical
import ClassicalFPP.SectionSixMatrixCongruence

/-! Algebraic coordinates relating the split and compact symplectic ends. -/

noncomputable section

open Matrix LieAlgebra
open scoped Matrix
set_option autoImplicit false

namespace ClassicalFPP.SplitSymplecticEnd

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "EndVector" => I ⊕ I → ℂ
local notation "M" => Matrix (I ⊕ I) (I ⊕ I) ℂ
local notation "sp" => LieAlgebra.Symplectic.sp I ℂ
local notation "J" => Matrix.J I ℂ

/-- The scalar in the symplectic Cayley matrix that gives equal
coordinates on the image of the original split line. -/
def endCayleyScalar : ℂ := (1 - Complex.I) / 2

private theorem endCayleyScalar_sq : endCayleyScalar * endCayleyScalar = -Complex.I / 2 := by
  unfold endCayleyScalar
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem endCayleyScalar_ne_zero : endCayleyScalar ≠ 0 := by
  intro h
  have hI := endCayleyScalar_sq
  rw [h, zero_mul] at hI
  exact (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by norm_num)) hI.symm

local notation "c" => endCayleyScalar
local notation "negativeI" => (-Complex.I)
local notation "I₀" => (1 : Matrix I I ℂ)

/-- This change of coordinates puts the native compact action in the
first diagonal block and carries the split axis to the end line. -/
def endCayleyMatrix (I : Type*) [Fintype I] [DecidableEq I] : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  let identity : Matrix I I ℂ := 1
  Matrix.fromBlocks (c • identity) ((c * negativeI) • identity) (c • identity) (-(c * negativeI) • identity)

def endCayleyInverse (I : Type*) [Fintype I] [DecidableEq I] : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  let identity : Matrix I I ℂ := 1
  Matrix.fromBlocks (-(c * negativeI) • identity) (-(c * negativeI) • identity) (-c • identity) (c • identity)

local notation "C" => endCayleyMatrix I
local notation "C'" => endCayleyInverse I

private theorem scalarEndCayley_diag : -(c * (c * negativeI)) + (c * negativeI) * -c = 1 := by
  calc
    _ = -2 * (c * c) * negativeI := by ring
    _ = 1 := by rw [endCayleyScalar_sq]; ring_nf; rw [Complex.I_sq]; ring

/-- The Cayley inverse is the algebraic matrix inverse. -/
theorem endCayley_mul_inverse : C * C' = 1 := by
  have h₁ : -(c * negativeI) * c + -c * (c * negativeI) = 1 := by
    linear_combination scalarEndCayley_diag
  have h₂ : -(c * negativeI) * c + c * (c * negativeI) = 0 := by ring
  have h₃ : -(c * negativeI) * c + -c * -(c * negativeI) = 0 := by ring
  have h₄ : -(c * negativeI) * c + c * -(c * negativeI) = 1 := by
    linear_combination scalarEndCayley_diag
  simp only [endCayleyMatrix, endCayleyInverse, Matrix.fromBlocks_multiply, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, ← add_smul,
    h₁, h₂, h₃, h₄, one_smul, zero_smul, Matrix.fromBlocks_one]

theorem endCayley_inverse_mul : C' * C = 1 := mul_eq_one_comm.mp endCayley_mul_inverse

/-- The two scalar blocks preserve the symplectic form. -/
theorem endCayley_preserves_form : (C).transpose * J * C = J := by
  have hc : c ^ 2 = -Complex.I / 2 := by simpa only [pow_two] using endCayleyScalar_sq
  simp only [endCayleyMatrix, Matrix.fromBlocks_transpose, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.J, Matrix.fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, add_zero, zero_add]
  ext a b
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
      Matrix.zero_apply, smul_eq_mul] <;>
    ring_nf <;> simp [hc] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem endCayleyInverse_preserves_form : (C').transpose * J * C' = J := by
  calc
    _ = (C').transpose * ((C).transpose * J * C) * C' := by rw [endCayley_preserves_form]
    _ = ((C').transpose * (C).transpose) * J * (C * C') := by noncomm_ring
    _ = J := by
      rw [← Matrix.transpose_mul, endCayley_mul_inverse, Matrix.transpose_one,
        Matrix.one_mul, Matrix.mul_one]

@[instance_reducible] private def endCayleyInverseInvertible : Invertible C' :=
  invertibleOfLeftInverse _ C endCayley_mul_inverse

/-- The comparison on the full symplectic Lie algebra. -/
def endCayleyLieEquiv : sp ≃ₗ⁅ℂ⁆ sp :=
  SectionSix.orthogonalFormCongruence J J C' endCayleyInverseInvertible endCayleyInverse_preserves_form

theorem endCayleyLieEquiv_matrix (Y : sp) : (endCayleyLieEquiv Y).val = C * Y.val * C' :=
  SectionSix.orthogonalFormCongruence_val_of_inverse _ _ _ endCayleyInverseInvertible
    endCayleyInverse_preserves_form _ endCayley_mul_inverse _

theorem endCayleyLieEquiv_symm_matrix (Y : sp) :
    (endCayleyLieEquiv.symm Y).val = C' * Y.val * C := by
  let X := endCayleyLieEquiv.symm Y
  have h : C * X.val * C' = Y.val :=
    (endCayleyLieEquiv_matrix X).symm.trans
      (congrArg Subtype.val (endCayleyLieEquiv.apply_symm_apply Y))
  calc
    X.val = (C' * C) * X.val * (C' * C) := by rw [endCayley_inverse_mul, Matrix.one_mul, Matrix.mul_one]
    _ = C' * (C * X.val * C') * C := by simp only [Matrix.mul_assoc]
    _ = C' * Y.val * C := by rw [h]

/-- The first diagonal block in these end coordinates is the native
compact phase of the original defining matrix. -/
theorem endCayley_compact_phase (A B : Matrix I I ℂ) :
    C * Matrix.fromBlocks A B (-B) A * C' =
      Matrix.fromBlocks (A + Complex.I • B) 0 0 (A - Complex.I • B) := by
  have hc : c ^ 2 = -Complex.I / 2 := by simpa only [pow_two] using endCayleyScalar_sq
  ext i k
  rcases i with i | i <;> rcases k with k | k <;>
    simp only [endCayleyMatrix, endCayleyInverse, Matrix.fromBlocks_multiply,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_add,
      Matrix.add_mul, smul_add, smul_smul, smul_neg, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul] <;>
    ring_nf <;> simp [hc] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

set_option maxHeartbeats 750000 in
/-- A compact block in the end coordinates has a skew matrix in the
original defining coordinates. Its native phase recovers the original
general linear matrix. -/
theorem endCayley_compactBlock_native (Y : Matrix I I ℂ) :
    let X := (endCayleyLieEquiv.symm ⟨compactBlock Y,compactBlock_mem_symplectic Y⟩).val;
    -X.transpose = X ∧ X.toBlocks₁₁ + Complex.I • X.toBlocks₁₂ = Y := by
  intro X
  let A := (1 / 2 : ℂ) • (Y - Y.transpose)
  let B := (-Complex.I / 2) • (Y + Y.transpose)
  have h : Complex.I * (-Complex.I / 2) = 1 / 2 := by
    calc
      _ = -(Complex.I ^ 2) / 2 := by ring
      _ = _ := by rw [Complex.I_sq, neg_neg]
  have h₁ : A + Complex.I • B = Y := by
    simp only [A, B, smul_smul, smul_add, smul_sub, h]
    module
  have h₂ : A - Complex.I • B = -Y.transpose := by
    simp only [A, B, smul_smul, smul_add, smul_sub, h]
    module
  have hX : X = Matrix.fromBlocks A B (-B) A := by
    have hc := endCayley_compact_phase A B
    rw [h₁,h₂] at hc
    change C * Matrix.fromBlocks A B (-B) A * C' = compactBlock Y at hc
    let T : sp := ⟨compactBlock Y, compactBlock_mem_symplectic Y⟩
    have hT : X = C' * T.val * C := endCayleyLieEquiv_symm_matrix T
    change X = C' * compactBlock Y * C at hT
    calc
      _ = C' * compactBlock Y * C := hT
      _ = C' * (C * Matrix.fromBlocks A B (-B) A * C') * C :=
        congrArg (fun Z : M ↦ C' * Z * C) hc.symm
      _ = (C' * C) * Matrix.fromBlocks A B (-B) A * (C' * C) := by noncomm_ring
      _ = _ := by rw [endCayley_inverse_mul, Matrix.one_mul, Matrix.mul_one]
  have hA : -A.transpose = A := by
    simp only [A,Matrix.transpose_smul,Matrix.transpose_sub,Matrix.transpose_transpose,
      ← smul_neg, neg_sub]
  have hB : B.transpose = B := by
    simp only [B,Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_transpose]
    rw [add_comm Y.transpose Y]
  rw [hX]
  exact ⟨by simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, hA, hB],
    by simpa only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂] using h₁⟩

/-- The ambient native coordinates and the end coordinates differ
by scalar matrices on the positive and negative halves. -/
theorem endCayley_ambient_phase [LinearOrder I] :
    Matrix.J I ℂ * ClassicalFPP.SectionFour.symplecticCayleyInverse I =
      Matrix.fromBlocks ((-Complex.I / c) • I₀) 0 0 (((1 / 2 : ℂ) / c) • I₀) * C := by
  have hc : c ≠ 0 := endCayleyScalar_ne_zero
  have h₁ : c * (-Complex.I / c) = -Complex.I := by rw [mul_comm c, div_mul_cancel₀ _ hc]
  have h₂ : c * -Complex.I * (-Complex.I / c) = -1 := by
    calc
      _ = (c * (-Complex.I / c)) * -Complex.I := by ring
      _ = Complex.I ^ 2 := by rw [h₁]; ring
      _ = _ := Complex.I_sq
  have h₃ : c * ((1 / 2 : ℂ) / c) = 1 / 2 := by rw [mul_comm c, div_mul_cancel₀ _ hc]
  have h₄ : -(c * -Complex.I) * ((1 / 2 : ℂ) / c) = Complex.I / 2 := by
    calc
      _ = -((c * ((1 / 2 : ℂ) / c)) * -Complex.I) := by ring
      _ = _ := by rw [h₃]; ring
  simp only [ClassicalFPP.SectionFour.symplecticCayleyInverse, Matrix.J, endCayleyMatrix,
    Matrix.fromBlocks_multiply, Matrix.one_mul,
    Matrix.mul_one, Matrix.neg_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, smul_zero,
    zero_add, add_zero, smul_neg, ← neg_smul, h₁, h₂, h₃, h₄, neg_one_smul]

/-- Conjugation by an original compact point acts by congruence on
the upper symmetric end direction. -/
theorem endCayley_upper_transport (A B U V Y : Matrix I I ℂ)
    (hO : (Matrix.fromBlocks A B (-B) A).transpose = Matrix.fromBlocks U V (-V) U) :
    let g := A + Complex.I • B
    let X := Matrix.fromBlocks (0 : Matrix I I ℂ) Y 0 0
    C * (Matrix.fromBlocks A B (-B) A * (C' * X * C) *
      Matrix.fromBlocks U V (-V) U) * C' =
      Matrix.fromBlocks (0 : Matrix I I ℂ) (g * Y * g.transpose) 0 0 := by
  intro g X
  have hU : U = A.transpose := by
    exact (congrArg Matrix.toBlocks₁₁ hO).symm
  have hV : V = -B.transpose := by
    simpa only [Matrix.fromBlocks_transpose,Matrix.transpose_neg,Matrix.toBlocks_fromBlocks₁₂]
      using (congrArg Matrix.toBlocks₁₂ hO).symm
  calc
    _ = (C * Matrix.fromBlocks A B (-B) A * C') * X *
        (C * Matrix.fromBlocks U V (-V) U * C') := by noncomm_ring
    _ = _ := by
      rw [endCayley_compact_phase,endCayley_compact_phase,hU,hV]
      simp only [g,X,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
        Matrix.transpose_add,Matrix.transpose_smul,smul_neg,sub_neg_eq_add]

section Restriction

variable {J₀ : Type*} [Fintype J₀] [DecidableEq J₀]
    (r : J₀ → I) (hr : Function.Injective r)

local notation "r₂" => Sum.map r r

include hr in
/-- The scalar Cayley blocks commute with restriction to any collection
of complete symplectic coordinate pairs. -/
theorem endCayley_conjugate_submatrix (Y : Matrix (I ⊕ I) (I ⊕ I) ℂ) :
    (C' * Y * C).submatrix r₂ r₂ =
      endCayleyInverse J₀ * Y.submatrix r₂ r₂ * endCayleyMatrix J₀ := by
  have hblock (U V W Z : Matrix I I ℂ) :
      (Matrix.fromBlocks U V W Z).submatrix r₂ r₂ =
        Matrix.fromBlocks (U.submatrix r r) (V.submatrix r r) (W.submatrix r r) (Z.submatrix r r) := by
    ext (a | a) (b | b) <;> rfl
  rw [← Matrix.fromBlocks_toBlocks Y, hblock]
  simp only [endCayleyInverse, endCayleyMatrix, Matrix.fromBlocks_multiply,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul,
    smul_add, smul_smul, Matrix.add_apply, Matrix.smul_apply, hblock]
  ext (a | a) (b | b) <;>
    simp [Matrix.submatrix_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, smul_add, Matrix.add_apply, Matrix.smul_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁,
      Matrix.toBlocks₂₂, smul_eq_mul, hr.eq_iff, smul_smul] <;>
    ring

end Restriction

/-- The original active coordinate is the line of the end calculation. -/
theorem endCayley_nativeLine (i : I) : C *ᵥ nativeEndLine i = c • endLine i := by
  rw [nativeEndLine, Matrix.mulVec_single_one]
  funext j
  rcases j with j | j <;>
    simp [endCayleyMatrix, endLine, Matrix.col_apply, Pi.smul_apply, Pi.single_apply,
      Matrix.smul_apply, Matrix.one_apply, eq_comm]

private theorem endCayley_pairing (u v : EndVector) : dotProduct (C *ᵥ u) (J *ᵥ (C *ᵥ v)) = dotProduct u (J *ᵥ v) := by
  calc
    _ = dotProduct (J *ᵥ (C *ᵥ v)) (C *ᵥ u) := dotProduct_comm _ _
    _ = dotProduct u ((C).transpose *ᵥ (J *ᵥ (C *ᵥ v))) :=
      (Matrix.dotProduct_transpose_mulVec C u (J *ᵥ (C *ᵥ v))).symm
    _ = _ := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, endCayley_preserves_form]
private theorem nativeEndLine_pair (i : I) (v : EndVector) :
    dotProduct v (J *ᵥ nativeEndLine i) = v (.inr i) := by
  rw [nativeEndLine, Matrix.mulVec_single_one]
  simp [Matrix.J, Matrix.col_apply, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- The perpendicular hyperplanes are carried into one another. -/
theorem endCayley_nativePerp_iff (i : I) (v : EndVector) :
    C *ᵥ v ∈ endPerp i ↔ v ∈ nativeEndPerp i := by
  have h := endCayley_pairing v (nativeEndLine i)
  rw [endCayley_nativeLine, Matrix.mulVec_smul, dotProduct_smul,
    endLine_symplectic_pair, nativeEndLine_pair] at h
  rw [endPerp_iff]
  change (C *ᵥ v) (.inr i) = (C *ᵥ v) (.inl i) ↔ v (.inr i) = 0
  rw [← sub_eq_zero, ← h]
  exact ⟨fun h ↦ by rw [h, smul_zero], fun h ↦ (smul_eq_zero.mp h).resolve_left endCayleyScalar_ne_zero⟩

/-- The Cayley map of perpendicular hyperplanes, with the scalar needed
for the rank-two matrices. -/
def endCayleyPerpEquiv (i : I) : nativeEndPerp i ≃ₗ[ℂ] endPerp i :=
  LinearEquiv.ofBijective
    (((c • Matrix.toLin' C).comp (nativeEndPerp i).subtype).codRestrict (endPerp i) (fun u ↦
      (endPerp i).smul_mem c ((endCayley_nativePerp_iff i u.val).mpr u.property))) (by
    constructor
    · intro u v h
      apply Subtype.ext
      have h' : c • (C *ᵥ u.val) = c • (C *ᵥ v.val) := congrArg Subtype.val h
      have h'' := (smul_right_injective EndVector endCayleyScalar_ne_zero) h'
      have ht := congrArg (fun x : EndVector ↦ C' *ᵥ x) h''
      simpa [Matrix.mulVec_mulVec, endCayley_inverse_mul] using ht
    · intro u
      let v := C' *ᵥ (c⁻¹ • u.val)
      have hv : C *ᵥ v = c⁻¹ • u.val := by
        rw [show v = C' *ᵥ (c⁻¹ • u.val) from rfl, Matrix.mulVec_mulVec, endCayley_mul_inverse,
          Matrix.one_mulVec]
      refine ⟨⟨v, (endCayley_nativePerp_iff i v).mp (hv ▸ (endPerp i).smul_mem c⁻¹ u.property)⟩, ?_⟩
      apply Subtype.ext
      change c • (C *ᵥ v) = u.val
      rw [hv, smul_smul, mul_inv_cancel₀ endCayleyScalar_ne_zero, one_smul])

/-- Conjugation sends the native rank-two matrix to the rank-two matrix
used in the end transition calculation. -/
theorem endCayley_nativeNilpotent (i : I) (v : nativeEndPerp i) :
    (endCayleyLieEquiv (nativeEndNilpotentLie i v.val)).val =
      endNilpotentLinear i (endCayleyPerpEquiv i v).val := by
  rw [endCayleyLieEquiv_matrix]
  have hJ : J * C' = (C).transpose * J := by
    calc
      _ = ((C).transpose * J * C) * C' := by rw [endCayley_preserves_form]
      _ = _ := by rw [Matrix.mul_assoc, endCayley_mul_inverse, Matrix.mul_one]
  let S := vecMulVec v.val (nativeEndLine i) + vecMulVec (nativeEndLine i) v.val
  change C * (S * J) * C' = endNilpotentLinear i (c • (C *ᵥ v.val))
  calc
    _ = (C * S) * (J * C') := by noncomm_ring
    _ = (C * S * (C).transpose) * J := by rw [hJ]; noncomm_ring
    _ = _ := by
      simp only [S, Matrix.mul_add, Matrix.add_mul, mul_vecMulVec, vecMulVec_mul,
        vecMul_transpose, endCayley_nativeLine, smul_vecMulVec, vecMulVec_smul]
      simp [endNilpotentLinear, Matrix.add_mul, vecMulVec_mul]
      rw [← Matrix.vecMul_vecMul, Matrix.vecMul_transpose]

set_option maxHeartbeats 750000 in
/-- The eigenvalue of the end line is the diagonal entry on the original
positive split axis. -/
theorem endCayley_preimage_line (i : I) (Y : endLineStabilizer i) :
    (endCayleyLieEquiv.symm (⟨Y.val, Y.property.1⟩ : sp)).val *ᵥ nativeEndLine i =
      endLineCharacter i Y • nativeEndLine i := by
  have hline : Y.val *ᵥ (C *ᵥ nativeEndLine i) =
      endLineCharacter i Y • (C *ᵥ nativeEndLine i) := by
    rw [endCayley_nativeLine, Matrix.mulVec_smul, endLineCharacter_action, smul_comm]
  have hmatrix : (endCayleyLieEquiv.symm (⟨Y.val, Y.property.1⟩ : sp)).val =
      C' * Y.val * C :=
    endCayleyLieEquiv_symm_matrix (⟨Y.val, Y.property.1⟩ : sp)
  have haction : (C' * Y.val * C) *ᵥ nativeEndLine i =
      endLineCharacter i Y • nativeEndLine i := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hline,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, endCayley_inverse_mul, Matrix.one_mulVec]
  exact (congrArg (fun T : M ↦ T *ᵥ nativeEndLine i) hmatrix).trans haction

/-- The native perpendicular row of a line stabilizer has the negative
of the active line eigenvalue. -/
theorem nativeEnd_dual_row (i : I) (X : sp) (eigenvalue : ℂ)
    (hX : X.val *ᵥ nativeEndLine i = eigenvalue • nativeEndLine i) :
    ∀ a : I ⊕ I, X.val (.inr i) a = if a = .inr i then -eigenvalue else 0 := by
  let l := nativeEndLine i
  have hJ : J *ᵥ l = Pi.single (.inr i) 1 := by
    rw [show l = Pi.single (.inl i) 1 from rfl, Matrix.mulVec_single_one]
    funext a
    rcases a with a | a <;> simp [Matrix.J, Matrix.col_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
  have h := X.property
  change X.val ∈ skewAdjointMatricesLieSubalgebra J at h
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at h
  change X.val.transpose * J = J * -X.val at h
  have hn : (-X.val) *ᵥ l = (-eigenvalue) • l := by
    simpa only [Matrix.neg_mulVec, neg_smul] using congrArg (fun z : EndVector ↦ -z) hX
  have he := congrArg (fun Z : M ↦ Z *ᵥ l) h
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hn, Matrix.mulVec_smul, hJ,
    Matrix.mulVec_single_one] at he
  intro a
  simpa [Matrix.col_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite] using
    congrFun he a

end ClassicalFPP.SplitSymplecticEnd
