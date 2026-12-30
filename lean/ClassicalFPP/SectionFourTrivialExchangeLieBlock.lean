import ClassicalFPP.SectionFourLemma47ParabolicTangent
import ClassicalFPP.SectionFourSymplecticRadical
import ClassicalFPP.SectionFourTrivialSignedLevi
import ClassicalFPP.MixedCartanCoordinates
import ClassicalFPP.SectionFourTrivialRelativeWallRadical
import ClassicalFPP.SectionFourTrivialAlgebraicRankOne
import ClassicalFPP.SectionFourOriginalCompactCartan
import Mathlib.Tactic.NoncommRing

/-! Matrix Lie blocks for an exchange of two positive split eigenspaces. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n r : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  (e : Fin r ⊕ I ≃ Fin n)

local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "sp" => LieAlgebra.Symplectic.sp (Fin n) ℂ
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

/-- Embed one matrix block and put zero on the complementary summand. -/
def exchangeBlockMatrix (Y : M) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.reindex e e (Matrix.fromBlocks Y 0 0 0)

private theorem exchangeBlockMatrix_mul (Y Z : M) :
    exchangeBlockMatrix e (Y * Z) = exchangeBlockMatrix e Y * exchangeBlockMatrix e Z := by
  change Matrix.reindexAlgEquiv ℂ ℂ e (Matrix.fromBlocks (Y * Z) 0 0 0) =
    Matrix.reindexAlgEquiv ℂ ℂ e (Matrix.fromBlocks Y 0 0 0) *
      Matrix.reindexAlgEquiv ℂ ℂ e (Matrix.fromBlocks Z 0 0 0)
  rw [← map_mul (Matrix.reindexAlgEquiv ℂ ℂ e)]
  simp [Matrix.fromBlocks_multiply]

/-- Extension of a matrix endomorphism by zero on a specified summand. -/
def exchangeBlockLieHom : M →ₗ⁅ℂ⁆ Matrix (Fin n) (Fin n) ℂ where
  toFun := exchangeBlockMatrix e
  map_add' Y Z := by
    ext i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    cases i <;> cases j <;> simp [exchangeBlockMatrix, Matrix.add_apply]
  map_smul' z Y := by
    apply (Matrix.reindexLinearEquiv ℂ ℂ e e).symm.injective
    simp [exchangeBlockMatrix, Matrix.fromBlocks_smul]
  map_lie' {Y Z} := by
    change exchangeBlockMatrix e (Y * Z - Z * Y) =
      exchangeBlockMatrix e Y * exchangeBlockMatrix e Z - exchangeBlockMatrix e Z * exchangeBlockMatrix e Y
    rw [← exchangeBlockMatrix_mul, ← exchangeBlockMatrix_mul]
    ext i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    cases i <;> cases j <;> simp [exchangeBlockMatrix, Matrix.sub_apply]

/-- The active general linear Lie algebra in the defining symplectic
coordinates, acting on the paired negative eigenspace by negative transpose. -/
def exchangeSymplecticLieBlock : M →ₗ⁅ℂ⁆ g :=
  symplecticComplexification.symm.toLieHom.comp
    (symplecticLevi.comp (exchangeBlockLieHom e))

theorem exchangeSymplecticLieBlock_matrix (Y : M) :
    (symplecticComplexification (exchangeSymplecticLieBlock e Y)).val =
      symplecticLeviMatrix (exchangeBlockMatrix e Y) := by
  exact congrArg Subtype.val (symplecticComplexification.apply_symm_apply _)

theorem exchangeBlockMatrix_nonzero (Y : M) (i j : Fin n)
    (h : exchangeBlockMatrix e Y i j ≠ 0) :
    ∃ a b : Fin r, i = e (.inl a) ∧ j = e (.inl b) ∧ Y a b ≠ 0 := by
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  rcases i with i | i <;> rcases j with j | j
  · refine ⟨i, j, rfl, rfl, ?_⟩
    simpa [exchangeBlockMatrix] using h
  all_goals simp [exchangeBlockMatrix] at h

/-- A matrix supported on the active block of the coarser split
Levi lies in that Levi for every active matrix entry. -/
theorem exchangeSymplecticLieBlock_mem_levi_of_support (y : Fin n → ℝ)
    (Y : M) (hgrade : ∀ a b : Fin r, Y a b ≠ 0 → y (e (.inl a)) = y (e (.inl b))) :
    exchangeSymplecticLieBlock e Y ∈ lemma47OriginalSplitLeviLie n y := by
  change symplecticComplexification (exchangeSymplecticLieBlock e Y) ∈ lemma47SplitLeviMatrixLie y
  apply (mem_lemma47SplitLeviMatrixLie _ _).mpr
  intro i j hij
  change (symplecticComplexification (exchangeSymplecticLieBlock e Y)).val i j = 0
  rw [exchangeSymplecticLieBlock_matrix]
  by_contra hn
  rcases i with i | i <;> rcases j with j | j
  · obtain ⟨a,b,ha,hb,hnz⟩ := exchangeBlockMatrix_nonzero e Y i j hn
    exact hij (ha ▸ hb ▸ hgrade a b hnz)
  · exact hn (Matrix.zero_apply i j)
  · exact hn (Matrix.zero_apply i j)
  · have h : exchangeBlockMatrix e Y j i ≠ 0 := fun hz ↦ hn (by
      change -exchangeBlockMatrix e Y j i = 0
      rw [hz, neg_zero])
    obtain ⟨a,b,ha,hb,hnz⟩ := exchangeBlockMatrix_nonzero e Y j i h
    exact hij (by change -y i = -y j; rw [ha,hb,hgrade a b hnz])

theorem exchangeSymplecticLieBlock_mem_levi (y : Fin n → ℝ)
    (hgrade : ∀ a b : Fin r, y (e (.inl a)) = y (e (.inl b))) (Y : M) :
    exchangeSymplecticLieBlock e Y ∈ lemma47OriginalSplitLeviLie n y :=
  exchangeSymplecticLieBlock_mem_levi_of_support e y Y (fun a b _ ↦ hgrade a b)

/-- The finer parabolic condition on this inclusion is the triangular
condition for the finer grades of the active axes. -/
theorem exchangeSymplecticLieBlock_mem_parabolic (x : Fin n → ℝ) (Y : M)
    (hY : ∀ a b : Fin r, x (e (.inl a)) < x (e (.inl b)) → Y a b = 0) :
    exchangeSymplecticLieBlock e Y ∈ lemma47OriginalSplitParabolicLie n x := by
  intro i j hij
  change (symplecticComplexification (exchangeSymplecticLieBlock e Y)).val i j = 0
  rw [exchangeSymplecticLieBlock_matrix]
  have hh : w x i < w x j := neg_lt_neg_iff.mp hij
  by_contra hn
  rcases i with i | i <;> rcases j with j | j
  · obtain ⟨a,b,ha,hb,hne⟩ := exchangeBlockMatrix_nonzero e Y i j hn
    apply hne
    apply hY
    change x i < x j at hh
    simpa only [ha, hb] using hh
  · exact hn (Matrix.zero_apply i j)
  · exact hn (Matrix.zero_apply i j)
  · have h : exchangeBlockMatrix e Y j i ≠ 0 := fun hz ↦ hn (by
      change -exchangeBlockMatrix e Y j i = 0
      rw [hz, neg_zero])
    obtain ⟨a,b,ha,hb,hne⟩ := exchangeBlockMatrix_nonzero e Y j i h
    apply hne
    change -x i < -x j at hh
    have hh' := neg_lt_neg_iff.mp hh
    exact hY a b (ha ▸ hb ▸ hh')

section Signed

variable (ε : Fin n → Bool)

/-- Permute the two symplectic axes on each selected coordinate plane. -/
def exchangeSignedAxes : (Fin n ⊕ Fin n) ≃ (Fin n ⊕ Fin n) where
  toFun := Sum.elim (fun i ↦ if ε i then .inr i else .inl i)
    (fun i ↦ if ε i then .inl i else .inr i)
  invFun := Sum.elim (fun i ↦ if ε i then .inr i else .inl i)
    (fun i ↦ if ε i then .inl i else .inr i)
  left_inv := by rintro (i | i) <;> cases h : ε i <;> simp [h]
  right_inv := by rintro (i | i) <;> cases h : ε i <;> simp [h]

def exchangeAxisSign : Fin n ⊕ Fin n → ℂ :=
  Sum.elim (fun i ↦ if ε i then -1 else 1) (fun _ ↦ 1)

theorem exchangeAxisSign_sq (i : Fin n ⊕ Fin n) :
    exchangeAxisSign ε i * exchangeAxisSign ε i = 1 := by
  rcases i with i | i
  · cases h : ε i <;> simp [exchangeAxisSign, h]
  · simp [exchangeAxisSign]

local notation "Q" => MixedCartanCoordinates.complexifyGroup (splitFlagSignChange ε)
local notation "σ" => exchangeSignedAxes ε
local notation "s" => exchangeAxisSign ε

private theorem exchangeSignChange_entry (i j : Fin n ⊕ Fin n) :
    (Q).val i j = if j = σ i then s i else 0 := by
  rcases i with i | i <;> rcases j with j | j <;>
    by_cases hij : j = i
  all_goals
    first
    | subst j
      cases h : ε i <;>
        simp [MixedCartanCoordinates.complexifyGroup, splitFlagSignChange, splitFlagSignChangeMatrix,
          exchangeSignedAxes, exchangeAxisSign, h]
    | cases h : ε i <;>
        simp [MixedCartanCoordinates.complexifyGroup, splitFlagSignChange, splitFlagSignChangeMatrix,
          exchangeSignedAxes, exchangeAxisSign, h, Matrix.diagonal_apply, hij, Ne.symm hij]

@[instance_reducible] private def exchangeSignChangeInvertible : Invertible (Q).val :=
  invertibleOfLeftInverse _ ((Q)⁻¹).val (congrArg Subtype.val (inv_mul_cancel (Q)))

def exchangeSignChangeLieEquiv : sp ≃ₗ⁅ℂ⁆ sp :=
  SectionSix.orthogonalFormCongruence (Matrix.J (Fin n) ℂ) (Matrix.J (Fin n) ℂ) (Q).val
    (exchangeSignChangeInvertible ε) (SymplecticGroup.mem_iff'.mp (Q).property)

theorem exchangeSignChangeLieEquiv_matrix (X : sp) :
    (exchangeSignChangeLieEquiv ε X).val = (Q)⁻¹.val * X.val * (Q).val :=
  SectionSix.orthogonalFormCongruence_val_of_inverse _ _ _ (exchangeSignChangeInvertible ε)
    (SymplecticGroup.mem_iff'.mp (Q).property) (Q)⁻¹.val
    (congrArg Subtype.val (inv_mul_cancel (Q))) X

theorem exchangeSignChangeLieEquiv_entry (X : sp) (i j : Fin n ⊕ Fin n) :
    (exchangeSignChangeLieEquiv ε X).val (σ i) (σ j) = (s i * s j) * X.val i j := by
  let Y := exchangeSignChangeLieEquiv ε X
  have hY : Y.val = (Q)⁻¹.val * X.val * (Q).val :=
    exchangeSignChangeLieEquiv_matrix ε X
  have hQ : (Q).val * (Q)⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel (Q))
  have he : (Q).val * Y.val = X.val * (Q).val := by
    rw [hY, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
  have he' := congrArg (fun T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ↦ T i (σ j)) he
  change ((Q).val * Y.val) i (σ j) = (X.val * (Q).val) i (σ j) at he'
  have hl : ((Q).val * Y.val) i (σ j) = s i * Y.val (σ i) (σ j) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · rw [exchangeSignChange_entry, if_pos rfl]
    · intro k _ hk
      rw [exchangeSignChange_entry, if_neg hk, zero_mul]
    · simp
  have hr : (X.val * (Q).val) i (σ j) = X.val i j * s j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [exchangeSignChange_entry, if_pos rfl]
    · intro k _ hk
      rw [exchangeSignChange_entry, if_neg ((σ).injective.ne (Ne.symm hk)), mul_zero]
    · simp
  rw [hl, hr] at he'
  calc
    Y.val (σ i) (σ j) = s i * (s i * Y.val (σ i) (σ j)) := by
      rw [← mul_assoc, exchangeAxisSign_sq, one_mul]
    _ = (s i * s j) * X.val i j := by rw [he']; ring

/-- The Lie inclusion on signed axes, obtained by symplectic changes
of basis on the corresponding coordinate planes. -/
def signedExchangeSymplecticLieBlock : M →ₗ⁅ℂ⁆ g :=
  (symplecticComplexification.symm.toLieHom.comp
    ((exchangeSignChangeLieEquiv ε).toLieHom.comp symplecticComplexification.toLieHom)).comp
      (exchangeSymplecticLieBlock e)

theorem signedExchangeSymplecticLieBlock_entry (Y : M) (i j : Fin n ⊕ Fin n) :
    (symplecticComplexification (signedExchangeSymplecticLieBlock e ε Y)).val (σ i) (σ j) =
      (s i * s j) * (symplecticLeviMatrix (exchangeBlockMatrix e Y)) i j := by
  change (symplecticComplexification (symplecticComplexification.symm
    (exchangeSignChangeLieEquiv ε (symplecticComplexification (exchangeSymplecticLieBlock e Y))))).val
      (σ i) (σ j) = _
  rw [LieEquiv.apply_symm_apply, exchangeSignChangeLieEquiv_entry, exchangeSymplecticLieBlock_matrix]

/-- In the original native compact coordinates, the signed exchange
of a skew matrix is conjugation by the diagonal quarter turns. -/
theorem signedExchangeSymplecticLieBlock_native_skew (Y : M) (hY : -Y.transpose = Y) :
    let z := Matrix.diagonal (fun i : Fin n ↦ if ε i then Complex.I else 1)
    let z' := Matrix.diagonal (fun i : Fin n ↦ if ε i then -Complex.I else 1)
    (originalNativeSymplecticMatrixCoordinates n).lie (signedExchangeSymplecticLieBlock e ε Y) =
      symplecticLevi (z * exchangeBlockMatrix e Y * z') := by
  intro z z'
  let U := exchangeBlockMatrix e Y
  let P := symplecticCayleyInverse (Fin n)
  let C := symplecticCayleyMatrix (Fin n)
  let R := Matrix.fromBlocks z 0 0 z'
  let R' := Matrix.fromBlocks z' 0 0 z
  let X := Matrix.fromBlocks U 0 0 U
  have hU : -U.transpose = U := by
    have h : -(Matrix.fromBlocks Y 0 0 (0 : Matrix I I ℂ)).transpose =
        Matrix.fromBlocks Y 0 0 (0 : Matrix I I ℂ) := by
      simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_neg, neg_zero, hY]
    ext i j
    exact congrArg (fun T : Matrix (Fin r ⊕ I) (Fin r ⊕ I) ℂ ↦ T (e.symm i) (e.symm j)) h
  have hX : (symplecticComplexification (exchangeSymplecticLieBlock e Y)).val = X := by
    rw [exchangeSymplecticLieBlock_matrix]
    change Matrix.fromBlocks U 0 0 (-U.transpose) = X
    rw [hU]
  have hz : z' * z = 1 := by
    rw [show z' = Matrix.diagonal _ from rfl, show z = Matrix.diagonal _ from rfl,
      Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      cases he : ε i <;> simp [he, Complex.I_sq]
    · simp [h]
  have hR : R' * R = 1 := by
    simp only [R, R', Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, hz, mul_eq_one_comm.mp hz, Matrix.fromBlocks_one]
  have hPQ : P * (Q).val = R * P := by
    change P * ((splitFlagSignChangeMatrix ε).map (algebraMap ℝ ℂ)) = R * P
    simp only [P, R, z, z', splitFlagSignChangeMatrix, Matrix.fromBlocks_map,
      Matrix.map_neg, Matrix.diagonal_map, map_zero, map_one, Matrix.fromBlocks_multiply,
      symplecticCayleyInverse, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.diagonal_mul_diagonal, Matrix.neg_mul, Matrix.mul_neg]
    ext i j
    rcases i with i | i <;> rcases j with j | j
    all_goals
      by_cases h : i = j
      · subst j
        cases he : ε i <;> simp [Matrix.fromBlocks, Matrix.diagonal_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.one_apply, he, Complex.I_sq] <;> ring_nf <;> norm_num [Complex.I_sq]
      · simp [Matrix.fromBlocks, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, h]
  have hQQ : (Q).val * (Q)⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel (Q))
  have hPQ' : P * (Q)⁻¹.val = R' * P := by
    calc
      _ = (R' * R) * (P * (Q)⁻¹.val) := by rw [hR, one_mul]
      _ = R' * ((R * P) * (Q)⁻¹.val) := by noncomm_ring
      _ = R' * P := by rw [← hPQ, Matrix.mul_assoc P, hQQ, mul_one]
  have hPX : P * X = X * P := by
    simp only [P, X, symplecticCayleyInverse, Matrix.fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, zero_add, add_zero, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_zero]
  have hPC : P * C = 1 := symplecticCayley_inverse_mul
  have hCayley :
      (symplecticCayley (symplecticComplexification (signedExchangeSymplecticLieBlock e ε Y))).val =
        R' * X * R := by
    have hJ : (symplecticComplexification (signedExchangeSymplecticLieBlock e ε Y)).val =
        (Q)⁻¹.val * X * (Q).val := by
      change (symplecticComplexification (symplecticComplexification.symm
        (exchangeSignChangeLieEquiv ε (symplecticComplexification (exchangeSymplecticLieBlock e Y))))).val = _
      rw [LieEquiv.apply_symm_apply]
      have h := SectionSix.orthogonalFormCongruence_val_of_inverse _ _ _ (exchangeSignChangeInvertible ε)
        (SymplecticGroup.mem_iff'.mp (Q).property) (Q)⁻¹.val
        (congrArg Subtype.val (inv_mul_cancel (Q))) (symplecticComplexification (exchangeSymplecticLieBlock e Y))
      rw [hX] at h
      exact h
    rw [symplecticCayley_apply, hJ]
    change P * ((Q)⁻¹.val * X * (Q).val) * C = _
    calc
      _ = (P * (Q)⁻¹.val) * X * (Q).val * C := by noncomm_ring
      _ = R' * (P * X) * (Q).val * C := by rw [hPQ']; noncomm_ring
      _ = R' * X * (P * (Q).val) * C := by rw [hPX]; noncomm_ring
      _ = R' * X * R := by
        rw [hPQ]
        calc
          _ = (R' * X * R) * (P * C) := by noncomm_ring
          _ = _ := by rw [hPC, mul_one]
  apply Subtype.ext
  change (symplecticPhaseLieEquiv (symplecticCartanLieCoordinates symplecticComplexification
    (signedExchangeSymplecticLieBlock e ε Y))).val =
    Matrix.fromBlocks (z * U * z') 0 0 (-(z * U * z').transpose)
  rw [symplecticPhaseLieEquiv_apply, symplecticCartanLieCoordinates_apply, hCayley]
  simp only [R', R, X, Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_neg, Matrix.diagonal_transpose, Matrix.transpose_zero, Matrix.mul_zero,
    Matrix.zero_mul, zero_add, add_zero, neg_zero, Matrix.transpose_mul]
  have hzT : z.transpose = z := Matrix.diagonal_transpose _
  have hz'T : z'.transpose = z' := Matrix.diagonal_transpose _
  congr 1 <;> simp only [hzT, hz'T, ← Matrix.mul_assoc] <;>
    simpa only [Matrix.mul_neg, Matrix.neg_mul] using
      (congrArg (fun A : Matrix (Fin n) (Fin n) ℂ ↦ z * A * z') hU)

private def exchangeReorientedGrading (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if ε i then -x i else x i

private theorem exchangeSignedAxes_grade (x : Fin n → ℝ) (i : Fin n ⊕ Fin n) :
    w x (σ i) = w (exchangeReorientedGrading ε x) i := by
  rcases i with i | i <;> cases h : ε i <;>
    simp [OrdinaryInduction.splitDiagonalWeights, exchangeSignedAxes, exchangeReorientedGrading, h]

/-- The signed Lie inclusion takes values in the original coarse Levi. -/
theorem signedExchangeSymplecticLieBlock_mem_levi_of_support (y : Fin n → ℝ)
    (Y : M) (h : ∀ a b : Fin r, Y a b ≠ 0 →
      w y (σ (.inl (e (.inl a)))) = w y (σ (.inl (e (.inl b))))) :
    signedExchangeSymplecticLieBlock e ε Y ∈ lemma47OriginalSplitLeviLie n y := by
  change symplecticComplexification (signedExchangeSymplecticLieBlock e ε Y) ∈ lemma47SplitLeviMatrixLie y
  apply (mem_lemma47SplitLeviMatrixLie _ _).mpr
  intro i j hij
  obtain ⟨i, rfl⟩ := (σ).surjective i
  obtain ⟨j, rfl⟩ := (σ).surjective j
  rw [exchangeSignedAxes_grade, exchangeSignedAxes_grade] at hij
  rw [signedExchangeSymplecticLieBlock_entry]
  have hs := exchangeSymplecticLieBlock_mem_levi_of_support e (exchangeReorientedGrading ε y) Y
    (fun a b hab ↦ (exchangeSignedAxes_grade ε y _).symm.trans
      ((h a b hab).trans (exchangeSignedAxes_grade ε y _)))
  have hz := (mem_lemma47SplitLeviMatrixLie _ _).mp hs i j hij
  change (symplecticComplexification (exchangeSymplecticLieBlock e Y)).val i j = 0 at hz
  rw [exchangeSymplecticLieBlock_matrix] at hz
  rw [hz, mul_zero]

theorem signedExchangeSymplecticLieBlock_mem_levi (y : Fin n → ℝ)
    (h : ∀ a b : Fin r, w y (σ (.inl (e (.inl a)))) = w y (σ (.inl (e (.inl b))))) (Y : M) :
    signedExchangeSymplecticLieBlock e ε Y ∈ lemma47OriginalSplitLeviLie n y :=
  signedExchangeSymplecticLieBlock_mem_levi_of_support e ε y Y (fun a b _ ↦ h a b)

/-- Upper triangular support relative to the signed fine grading is
exactly what is needed for the inclusion in the original fine parabolic. -/
theorem signedExchangeSymplecticLieBlock_mem_parabolic (x : Fin n → ℝ) (Y : M)
    (h : ∀ a b : Fin r, w x (σ (.inl (e (.inl a)))) < w x (σ (.inl (e (.inl b)))) → Y a b = 0) :
    signedExchangeSymplecticLieBlock e ε Y ∈ lemma47OriginalSplitParabolicLie n x := by
  intro i j hij
  obtain ⟨i, rfl⟩ := (σ).surjective i
  obtain ⟨j, rfl⟩ := (σ).surjective j
  change -w x (σ j) < -w x (σ i) at hij
  rw [exchangeSignedAxes_grade, exchangeSignedAxes_grade] at hij
  change (symplecticComplexification (signedExchangeSymplecticLieBlock e ε Y)).val (σ i) (σ j) = 0
  rw [signedExchangeSymplecticLieBlock_entry]
  have hs := exchangeSymplecticLieBlock_mem_parabolic e (exchangeReorientedGrading ε x) Y
    (fun a b hab ↦ h a b (by
      rw [exchangeSignedAxes_grade, exchangeSignedAxes_grade]
      exact hab))
  have hz := hs (i := i) (j := j) hij
  change (symplecticComplexification (exchangeSymplecticLieBlock e Y)).val i j = 0 at hz
  rw [exchangeSymplecticLieBlock_matrix] at hz
  rw [hz, mul_zero]

/-- Removing the complementary coordinates recovers the input of the
signed general linear Lie block. -/
theorem signedExchangeSymplecticLieBlock_injective :
    Function.Injective (signedExchangeSymplecticLieBlock e ε) := by
  intro Y Z h
  ext i j
  let p := (Sum.inl (e (.inl i)) : Fin n ⊕ Fin n)
  let q := (Sum.inl (e (.inl j)) : Fin n ⊕ Fin n)
  have hh := congrArg (fun X : g ↦ (symplecticComplexification X).val (σ p) (σ q)) h
  rw [signedExchangeSymplecticLieBlock_entry, signedExchangeSymplecticLieBlock_entry] at hh
  have hs (i : Fin n ⊕ Fin n) : s i ≠ 0 := by
    intro h
    simpa [h] using exchangeAxisSign_sq ε i
  apply mul_left_cancel₀ (mul_ne_zero (hs p) (hs q))
  simpa [p, q, symplecticLeviMatrix, exchangeBlockMatrix] using hh

section SupportedBlock

local notation "Ax" => Fin n ⊕ Fin n
local notation "a" i:arg => e (Sum.inl i)
local notation "A" => symplecticComplexification (I := Fin n)
local notation "F" => exchangeSignChangeLieEquiv ε
local notation "J" => signedExchangeSymplecticLieBlock e ε

variable (S : Fin r → Fin r → Prop)

/-- Recover the active matrix of a symplectic element supported on a
signed general linear block and its paired negative block. -/
theorem exists_signedExchangeSymplecticLieBlock_of_support (X : g)
    (hX : ∀ i j : Ax, (A X).val (σ i) (σ j) ≠ 0 →
      ∃ p q : Fin r, S p q ∧
        ((i = .inl (a p) ∧ j = .inl (a q)) ∨ (i = .inr (a q) ∧ j = .inr (a p)))) :
    ∃ Y : M, (∀ p q, Y p q ≠ 0 → S p q) ∧ J Y = X := by
  let T := (F).symm (A X)
  let Y : M := fun i j ↦ T.val (.inl (a i)) (.inl (a j))
  have hF : F T = A X := (F).apply_symm_apply _
  have hs (i : Ax) : s i ≠ 0 := by
    intro h
    simpa [h] using exchangeAxisSign_sq ε i
  have hSupp (i j : Ax) (h : T.val i j ≠ 0) :
      ∃ p q : Fin r, S p q ∧
        ((i = .inl (a p) ∧ j = .inl (a q)) ∨ (i = .inr (a q) ∧ j = .inr (a p))) := by
    apply hX i j
    rw [← hF, exchangeSignChangeLieEquiv_entry]
    exact mul_ne_zero (mul_ne_zero (hs i) (hs j)) h
  refine ⟨Y, ?_, ?_⟩
  · intro p q h
    obtain ⟨p', q', h', h'pos | h'neg⟩ := hSupp (.inl (a p)) (.inl (a q)) h
    · have hp : p = p' := Sum.inl.inj (e.injective (Sum.inl.inj h'pos.1))
      have hq : q = q' := Sum.inl.inj (e.injective (Sum.inl.inj h'pos.2))
      simpa only [hp, hq] using h'
    · exact (Sum.inl_ne_inr h'neg.1).elim
  · apply (A).injective
    apply (F).symm.injective
    change (F).symm (A ((A).symm (F (A (exchangeSymplecticLieBlock e Y))))) = T
    rw [LieEquiv.apply_symm_apply, LieEquiv.symm_apply_apply]
    apply Subtype.ext
    rw [exchangeSymplecticLieBlock_matrix]
    have h11 : T.val.toBlocks₁₁ = exchangeBlockMatrix e Y := by
      ext i j
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨j, rfl⟩ := e.surjective j
      rcases i with i | i <;> rcases j with j | j
      · simp only [exchangeBlockMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_apply_apply]
        rfl
      all_goals
        simp only [exchangeBlockMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
        by_contra hn
        obtain ⟨p, q, _, hpos | hneg⟩ := hSupp _ _ hn
        · first
          | exact Sum.inr_ne_inl (e.injective (Sum.inl.inj hpos.1))
          | exact Sum.inr_ne_inl (e.injective (Sum.inl.inj hpos.2))
        · exact Sum.inl_ne_inr hneg.1
    have h12 : T.val.toBlocks₁₂ = 0 := by
      ext i j
      by_contra hn
      obtain ⟨_, _, _, hpos | hneg⟩ := hSupp (.inl i) (.inr j) hn
      · exact Sum.inr_ne_inl hpos.2
      · exact Sum.inl_ne_inr hneg.1
    have h21 : T.val.toBlocks₂₁ = 0 := by
      ext i j
      by_contra hn
      obtain ⟨_, _, _, hpos | hneg⟩ := hSupp (.inr i) (.inl j) hn
      · exact Sum.inr_ne_inl hpos.1
      · exact Sum.inl_ne_inr hneg.2
    have h22 : T.val.toBlocks₂₂ = -T.val.toBlocks₁₁.transpose := by
      have hp := T.property
      rw [← Matrix.fromBlocks_toBlocks T.val, fromBlocks_mem_sp] at hp
      exact hp.1
    rw [← Matrix.fromBlocks_toBlocks T.val, h22, h11, h12, h21]
    rfl

end SupportedBlock
section TwoAxes

local notation "Ax" => Fin n ⊕ Fin n
local notation "E₀₁" => (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))

variable (e₂ : Fin 2 ⊕ I ≃ Fin n) (x y : Fin n → ℝ)

local notation "W" => (LinearMap.range (lemma47SplitRelativeData x).radicalEmbedding ⊓
  (lemma47OriginalSplitLeviLie n y).toSubmodule)
local notation "A" => symplecticComplexification (I := Fin n)
local notation "a" => e₂ (Sum.inl (0 : Fin 2))
local notation "b" => e₂ (Sum.inl (1 : Fin 2))
local notation "J" => signedExchangeSymplecticLieBlock e₂ ε

theorem splitRelativeWallRadical_mem_iff (X : g) : X ∈ W ↔
    ∀ i j : Ax, (A X).val i j ≠ 0 → w x j < w x i ∧ w y i = w y j := by
  change (X ∈ LinearMap.range (lemma47SplitRelativeData x).radicalEmbedding ∧
    A X ∈ lemma47SplitLeviMatrixLie y) ↔ _
  rw [lemma47SplitRelativeRadical_mem_iff, mem_lemma47SplitLeviMatrixLie]
  constructor
  · rintro ⟨h₁, h₂⟩ i j h
    exact ⟨lt_of_not_ge (fun hb ↦ h (h₁ i j hb)), not_not.mp (fun hb ↦ h (h₂ i j hb))⟩
  · intro h
    exact ⟨fun i j hxy ↦ by_contra fun hz ↦ (not_lt_of_ge hxy) (h i j hz).1,
      fun i j hy ↦ by_contra fun hz ↦ hy (h i j hz).2⟩

/-- When the two strict entries lost on coarsening are precisely a
short symplectic root and its paired entry, the actual relative radical
is the line generated by that root. The statement uses the original
signed grading and the original complexified Lie algebra. -/
theorem signedTwoLineRelativeRadical_eq_span
    (hwall : ∀ i j : Ax, (w x (σ j) < w x (σ i) ∧ w y (σ i) = w y (σ j)) ↔
      (i = .inl a ∧ j = .inl b) ∨ (i = .inr b ∧ j = .inr a)) :
    W = Submodule.span ℂ {J E₀₁} := by
  have hM : exchangeBlockMatrix e₂ E₀₁ = Matrix.single a b 1 := by
    ext i j
    obtain ⟨i, rfl⟩ := e₂.surjective i
    obtain ⟨j, rfl⟩ := e₂.surjective j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [exchangeBlockMatrix, Matrix.single_apply]
  have hroot : J E₀₁ ∈ W := by
    rw [splitRelativeWallRadical_mem_iff]
    intro i j hne
    obtain ⟨i, rfl⟩ := (σ).surjective i
    obtain ⟨j, rfl⟩ := (σ).surjective j
    apply (hwall i j).mpr
    rw [signedExchangeSymplecticLieBlock_entry, hM] at hne
    rcases i with i | i <;> rcases j with j | j
    · left
      by_contra hn
      apply hne
      change (s (.inl i) * s (.inl j)) * (Matrix.single a b 1 : Matrix (Fin n) (Fin n) ℂ) i j = 0
      rw [Matrix.single_apply, if_neg (fun h ↦ hn ⟨congrArg Sum.inl h.1.symm, congrArg Sum.inl h.2.symm⟩), mul_zero]
    · simp [symplecticLeviMatrix] at hne
    · simp [symplecticLeviMatrix] at hne
    · right
      by_contra hn
      apply hne
      change (s (.inr i) * s (.inr j)) * (-(Matrix.single a b 1 : Matrix (Fin n) (Fin n) ℂ) j i) = 0
      rw [Matrix.single_apply, if_neg (fun h ↦ hn ⟨congrArg Sum.inr h.2.symm, congrArg Sum.inr h.1.symm⟩),
        neg_zero, mul_zero]
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hroot))
  intro X hX
  let T := (exchangeSignChangeLieEquiv ε).symm (A X)
  have hT : exchangeSignChangeLieEquiv ε T = A X := LieEquiv.apply_symm_apply _ _
  have hsupp (i j : Ax) (hne : T.val i j ≠ 0) :
      (i = .inl a ∧ j = .inl b) ∨ (i = .inr b ∧ j = .inr a) := by
    apply (hwall i j).mp
    apply (splitRelativeWallRadical_mem_iff x y X).mp hX (σ i) (σ j)
    rw [← hT, exchangeSignChangeLieEquiv_entry]
    have hs₀ (i : Ax) : s i ≠ 0 := by
      intro h
      simpa [h] using exchangeAxisSign_sq ε i
    exact mul_ne_zero (mul_ne_zero (hs₀ i) (hs₀ j)) hne
  let z := T.val (.inl a) (.inl b)
  refine Submodule.mem_span_singleton.mpr ⟨z, ?_⟩
  apply (A).injective
  apply (exchangeSignChangeLieEquiv ε).symm.injective
  change (exchangeSignChangeLieEquiv ε).symm (A (z • J E₀₁)) = T
  rw [map_smul, map_smul]
  have hz : (exchangeSignChangeLieEquiv ε).symm (A (J E₀₁)) = symplecticLevi (exchangeBlockMatrix e₂ E₀₁) := by
    change (exchangeSignChangeLieEquiv ε).symm (A ((A).symm (exchangeSignChangeLieEquiv ε
      (A (exchangeSymplecticLieBlock e₂ E₀₁))))) = _
    rw [LieEquiv.apply_symm_apply, LieEquiv.symm_apply_apply, exchangeSymplecticLieBlock]
    exact LieEquiv.apply_symm_apply _ _
  rw [hz]
  apply Subtype.ext
  change z • symplecticLeviMatrix (exchangeBlockMatrix e₂ E₀₁) = T.val
  rw [hM]
  have hD : T.val.toBlocks₂₂ = -T.val.toBlocks₁₁.transpose := by
    have ht := T.property
    rw [← Matrix.fromBlocks_toBlocks T.val, fromBlocks_mem_sp] at ht
    exact ht.1
  have hA : Matrix.single a b z = T.val.toBlocks₁₁ := by
    ext i j
    by_cases hij : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := hij
      rw [Matrix.single_apply, if_pos ⟨rfl, rfl⟩]
      rfl
    · rw [Matrix.single_apply, if_neg hij]
      by_contra hne
      rcases hsupp (.inl i) (.inl j) (Ne.symm hne) with hs | hs
      · exact hij ⟨(Sum.inl.inj hs.1).symm, (Sum.inl.inj hs.2).symm⟩
      · exact Sum.inl_ne_inr hs.1
  have hB : T.val.toBlocks₁₂ = 0 := by
    ext i j
    by_contra hne
    rcases hsupp (.inl i) (.inr j) hne with hs | hs
    · exact Sum.inr_ne_inl hs.2
    · exact Sum.inl_ne_inr hs.1
  have hC : T.val.toBlocks₂₁ = 0 := by
    ext i j
    by_contra hne
    rcases hsupp (.inr i) (.inl j) hne with hs | hs
    · exact Sum.inr_ne_inl hs.1
    · exact Sum.inl_ne_inr hs.2
  rw [← Matrix.fromBlocks_toBlocks T.val, hD, ← hA, hB, hC]
  simp only [symplecticLeviMatrix, Matrix.fromBlocks_smul, smul_zero, smul_neg,
    ← Matrix.transpose_smul, Matrix.smul_single, smul_eq_mul, mul_one]

private theorem halfTrace_of_line {U : Type*} [AddCommGroup U] [Module ℂ U]
    (T : Module.End ℂ U) (v : U) (hv : v ≠ 0)
    (hs : ∀ u : U, ∃ z : ℂ, z • v = u)
    (d : ℂ) (hT : T v = (2 * d) • v) :
    (1 / 2 : ℂ) * LinearMap.trace ℂ U T = d := by
  let F : ℂ →ₗ[ℂ] U := LinearMap.id.smulRight v
  let f : ℂ ≃ₗ[ℂ] U :=
    LinearEquiv.ofBijective F ⟨smul_left_injective ℂ hv, hs⟩
  have ht : f.symm.conj T = (2 * d) • LinearMap.id := by
    apply LinearMap.ext
    intro z
    apply f.injective
    change f (f.symm (T (f z))) = f ((2 * d) • z)
    rw [f.apply_symm_apply, map_smul]
    change T (z • v) = (2 * d) • (z • v)
    rw [T.map_smul, hT, smul_comm z (2 * d)]
  rw [← LinearMap.trace_conj' T f.symm, ht]
  exact rankOneCompact_nilradical_halfTrace d

set_option maxHeartbeats 640000 in
/-- The normalized half trace of an actual two-line relative radical
is the diagonal coordinate of the traceless split Cartan element. -/
theorem signedTwoLineRelativeRadical_halfTrace
    (hwall : ∀ i j : Ax, (w x (σ j) < w x (σ i) ∧ w y (σ i) = w y (σ j)) ↔
      (i = .inl a ∧ j = .inl b) ∨ (i = .inr b ∧ j = .inr a))
    (Y : RealPlane.planeLie) (hY : Y.val 1 0 = 0)
    (X : ↥(lemma47OriginalSplitParabolicLie n x ⊓ lemma47OriginalSplitLeviLie n y))
    (hX : X.val = J Y.val) :
    (1 / 2 : ℂ) * LinearMap.trace ℂ (↥W) (lemma47SplitRelativeRadicalAdjoint x y X) = Y.val 0 0 := by
  let E := J E₀₁
  have hW : W = Submodule.span ℂ {E} := signedTwoLineRelativeRadical_eq_span ε e₂ x y hwall
  have hE : E ∈ W := hW ▸ Submodule.mem_span_singleton_self E
  have hE₀ : E ≠ 0 := by
    intro h
    have he := congrArg (fun T : g ↦ (A T).val (σ (.inl a)) (σ (.inl b))) h
    change (A (J E₀₁)).val (σ (.inl a)) (σ (.inl b)) = _ at he
    rw [signedExchangeSymplecticLieBlock_entry, map_zero] at he
    have hs₀ (i : Ax) : s i ≠ 0 := by
      intro h
      simpa [h] using exchangeAxisSign_sq ε i
    apply mul_ne_zero (hs₀ (.inl a)) (hs₀ (.inl b))
    simpa [symplecticLeviMatrix, exchangeBlockMatrix, Matrix.single_apply] using he
  let v : ↥W := ⟨E, hE⟩
  have hv₀ : v ≠ 0 := fun hz ↦ hE₀ (congrArg Subtype.val hz)
  have hspan (z : ↥W) : ∃ c : ℂ, c • v = z := by
    have hz : z.val ∈ Submodule.span ℂ {E} := hW ▸ z.property
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨c, Subtype.ext hc⟩
  let T := lemma47SplitRelativeRadicalAdjoint x y X
  let d := Y.val 0 0
  have ht := Y.property
  change Y.val.trace = 0 at ht
  have hd : Y.val 1 1 = -d := by
    rw [Matrix.trace, Fin.sum_univ_two] at ht
    change d + Y.val 1 1 = 0 at ht
    linear_combination ht
  have hl : ⁅Y.val, E₀₁⁆ = (2 * d) • E₀₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Ring.lie_def, Matrix.sub_apply, Matrix.mul_fin_two, Matrix.single_apply, hY, hd, d] <;> ring
  have hv : T v = (2 * d) • v := by
    apply Subtype.ext
    change ⁅X.val, E⁆ = (2 * d) • E
    rw [hX, ← (J).map_lie, hl, map_smul]
  exact halfTrace_of_line T v hv₀ hspan d hv

end TwoAxes
end Signed
end ClassicalFPP.SectionFour
