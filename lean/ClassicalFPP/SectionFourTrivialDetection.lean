import ClassicalFPP.SectionFourDeformation
import ClassicalFPP.SectionFourLemma47Pieri
import ClassicalFPP.SectionFourMatrixCasimir
import ClassicalFPP.SectionFourOriginalNoncompactRadical

/-! The tensor Casimir and evaluation on a moving trivial line. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation "I" => Fin (n + 1)
local notation "M" => Matrix I I ℂ
local notation "W" => symmetricMatrices I

/-- The cross term of the trace Casimir on the tensor product of two
matrix representations. -/
def matrixCrossCasimir {U : Type*} [AddCommGroup U] [Module ℂ U]
    (ρ : M →ₗ⁅ℂ⁆ Module.End ℂ V) (σ : M →ₗ⁅ℂ⁆ Module.End ℂ U) :
    Module.End ℂ (V ⊗[ℂ] U) :=
  ∑ i, ∑ j, TensorProduct.map (ρ (Matrix.single i j 1)) (σ (Matrix.single j i 1))

/-- The trace Casimir on the diagonal action is the sum of its two
individual actions and twice the cross term. -/
theorem matrixTraceCasimir_tensor {U : Type*} [AddCommGroup U] [Module ℂ U]
    (ρ : M →ₗ⁅ℂ⁆ Module.End ℂ V) (σ : M →ₗ⁅ℂ⁆ Module.End ℂ U) :
    matrixTraceCasimir (matrixTensorLieHom ρ σ) =
      TensorProduct.map (matrixTraceCasimir ρ) LinearMap.id +
      TensorProduct.map LinearMap.id (matrixTraceCasimir σ) +
      (2 : ℂ) • matrixCrossCasimir ρ σ := by
  apply TensorProduct.ext'
  intro v u
  simp only [matrixTraceCasimir, matrixCrossCasimir, matrixTensorLieHom_apply,
    matrixTensorOperator, LinearMap.sum_apply, Module.End.mul_apply, LinearMap.add_apply,
    TensorProduct.map_tmul, map_add, LinearMap.id_apply, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, LinearMap.smul_apply]
  rw [Finset.smul_sum]
  simp only [Finset.smul_sum, Finset.sum_add_distrib, two_smul]
  have h := Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset I))
    (f := fun i j ↦ ρ (Matrix.single i j 1) v ⊗ₜ[ℂ] σ (Matrix.single j i 1) u)
  rw [← h]
  abel

/-- Adding two boxes to the first row changes the trace-Casimir scalar
by the scalar of the symmetric square plus four times the first entry. -/
theorem matrixCasimirValue_add_first_two (η : I → ℂ) :
    matrixCasimirValue (fun i ↦ η i + if i = 0 then 2 else 0) =
      matrixCasimirValue η + (4 + 2 * (n : ℂ)) + 4 * η 0 := by
  have hs (i : I) : (η i + (if i = 0 then 2 else 0)) ^ 2 =
      η i ^ 2 + if i = 0 then 4 * η 0 + 4 else 0 := by
    split_ifs with h
    · subst i
      ring
    · ring
  have hr (i : I) : (∑ j with i < j,
      ((η i + if i = 0 then 2 else 0) - (η j + if j = 0 then 2 else 0))) =
      (∑ j with i < j, (η i - η j)) + if i = 0 then 2 * (n : ℂ) else 0 := by
    classical
    by_cases hi : i = 0
    · subst i
      have hc : (Finset.univ.filter (fun j : I ↦ (0 : I) < j)).card = n := by
        have h : Finset.univ.filter (fun j : I ↦ (0 : I) < j) = Finset.univ.erase 0 := by
          ext j
          simp [Fin.pos_iff_ne_zero]
        rw [h, Finset.card_erase_of_mem (Finset.mem_univ _)]
        simp
      simp only [if_true, ← hc, ← nsmul_eq_mul', ← Finset.sum_const]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≠ 0 := (ne_of_gt (Finset.mem_filter.mp hj).2)
      simp [hj']
      ring
    · simp only [hi, if_false, add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≠ 0 := ne_of_gt ((Fin.zero_le i).trans_lt (Finset.mem_filter.mp hj).2)
      simp [hj']
  simp only [matrixCasimirValue, hs, hr, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

/-- The trace pairing with the projection onto the moving line coordinates
is the split central functional on the upper symmetric square. -/
def movingLineDiagonal (S : Finset I) : W →ₗ[ℂ] ℂ :=
  ∑ a ∈ S, (Matrix.entryLinearMap ℂ ℂ a a).comp (symmetricMatrices I).subtype

/-- Evaluation of the moving tensor action at the identity. Here `φ` is
the evaluation on the lowest compact type, and the upper symmetric
matrix is paired with the split direction on the moving real lines. -/
def movingLineTensorEvaluation {E : Type*} [AddCommGroup E] [Module ℂ E]
    (S : Finset I) (φ : V →ₗ[ℂ] E) : V ⊗[ℂ] W →ₗ[ℂ] E :=
  (TensorProduct.rid ℂ E).toLinearMap.comp (TensorProduct.map φ (movingLineDiagonal S))

@[simp] theorem movingLineTensorEvaluation_tmul {E : Type*} [AddCommGroup E] [Module ℂ E]
    (S : Finset I) (φ : V →ₗ[ℂ] E) (w : V) (B : W) :
    movingLineTensorEvaluation S φ (w ⊗ₜ[ℂ] B) = (∑ a ∈ S, B.val a a) • φ w := by
  simp [movingLineTensorEvaluation, movingLineDiagonal]

private theorem diagonal_symmetricRoot (S : Finset I) (i j : I) :
    (∑ a ∈ S, (symmetricRoot i j).val a a) = if i = j ∧ i ∈ S then 2 else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    simp [symmetricRoot, Matrix.single_apply, Finset.sum_add_distrib]
    split_ifs <;> norm_num
  · have h (a : I) : (symmetricRoot i j).val a a = 0 :=
      symmetricRoot_diagonal_zero i j hij a
    simp [h, hij]

private theorem single_action_symmetricRoot (i j a b : I) :
    symmetricMatrixAction (Matrix.single j i 1) (symmetricRoot a b) =
      (if i = a then symmetricRoot j b else 0) + (if i = b then symmetricRoot a j else 0) := by
  classical
  have hunit (p q r s : I) : (Matrix.single p q 1 : M) * Matrix.single r s 1 =
      (if q = r then Matrix.single p s (1 : ℂ) else 0) := by
    by_cases h : q = r
    · subst r
      simp
    · rw [if_neg h, Matrix.single_mul_single_of_ne _ _ _ _ h]
  apply Subtype.ext
  simp only [symmetricMatrixAction_val, symmetricRoot, Matrix.transpose_single, mul_add,
    add_mul, hunit, eq_comm (a := a) (b := i), eq_comm (a := b) (b := i)]
  by_cases ha : i = a <;> by_cases hb : i = b
  · simp only [if_pos ha, if_pos hb, Submodule.coe_add]
    abel
  · simp only [if_pos ha, if_neg hb, add_zero, zero_add]
  · simp only [if_neg ha, if_pos hb, add_zero, zero_add]
    abel
  · simp only [if_neg ha, if_neg hb, add_zero, zero_add, Submodule.coe_zero]

private theorem single_action_square (i j a : I) :
    symmetricMatrixAction (Matrix.single j i 1) (symmetricRoot a a) =
      if i = a then (2 : ℂ) • symmetricRoot j a else 0 := by
  classical
  rw [single_action_symmetricRoot]
  have hs : symmetricRoot a j = symmetricRoot j a := by
    apply Subtype.ext
    exact add_comm _ _
  rw [hs]
  by_cases h : i = a <;> simp [h, two_smul]

/-- The trace Casimir acts on the symmetric square by its highest-weight
scalar. The elementary symmetric matrices are generated from the square
of the first coordinate by matrix units. -/
theorem symmetricSquare_traceCasimir (B : W) :
    matrixTraceCasimir symmetricMatrixLieHom B = (4 + 2 * (n : ℂ)) • B := by
  let σ : M →ₗ⁅ℂ⁆ Module.End ℂ W := symmetricMatrixLieHom
  letI : LieRingModule M W := LieRingModule.compLieHom W σ
  letI : LieModule ℂ M W := LieModule.compLieHom W σ
  let v : W := symmetricRoot 0 0
  let S := LieSubmodule.lieSpan ℂ M {v}
  have hv : v ∈ S := LieSubmodule.subset_lieSpan (by simp)
  have hfirst (a : I) : symmetricRoot a 0 ∈ S := by
    have h := S.lie_mem (x := Matrix.single a 0 (1 : ℂ)) hv
    change symmetricMatrixAction (Matrix.single a 0 1) (symmetricRoot 0 0) ∈ S at h
    rw [single_action_square, if_pos rfl] at h
    exact (S.toSubmodule.smul_mem_iff (show (2 : ℂ) ≠ 0 by norm_num)).mp h
  have hall (a b : I) : symmetricRoot a b ∈ S := by
    by_cases hb : b = 0
    · subst b
      exact hfirst a
    · have h := S.lie_mem (x := Matrix.single a 0 (1 : ℂ)) (hfirst b)
      change symmetricMatrixAction (Matrix.single a 0 1) (symmetricRoot b 0) ∈ S at h
      rw [single_action_symmetricRoot, if_neg (Ne.symm hb), if_pos rfl, zero_add] at h
      have he : symmetricRoot b a = symmetricRoot a b := Subtype.ext (add_comm _ _)
      exact he ▸ h
  have hgen : S = ⊤ := by
    apply top_unique
    intro B _
    rw [← symmetricRoot_sum B]
    exact S.toSubmodule.smul_mem _ (S.toSubmodule.sum_mem fun a _ ↦
      S.toSubmodule.sum_mem fun b _ ↦ S.toSubmodule.smul_mem _ (hall a b))
  let μ : I → ℂ := fun a ↦ if a = 0 then 2 else 0
  have hD (a : I) : σ (Matrix.single a a 1) v = μ a • v := by
    change symmetricMatrixAction (Matrix.single a a 1) (symmetricRoot 0 0) = _
    rw [single_action_square]
    by_cases ha : a = 0 <;> simp [ha, μ, v]
  have hE (i j : I) (hij : i < j) : σ (Matrix.single i j 1) v = 0 :=
    symmetric_singleAction_zero i j 0 0 (ne_of_gt ((Fin.zero_le i).trans_lt hij))
      (ne_of_gt ((Fin.zero_le i).trans_lt hij))
  have hs : matrixCasimirValue μ = 4 + 2 * (n : ℂ) := by
    simpa [μ, matrixCasimirValue] using matrixCasimirValue_add_first_two (n := n) (fun _ ↦ 0)
  have h := matrixTraceCasimir_highest σ μ v hD hE
  rw [hs] at h
  exact matrixTraceCasimir_eq_scalar_of_cyclic v hgen _ h B

section HighestWeight

open LieModule

private local instance trivialDetectionSymmetricLieRing : LieRingModule M W :=
  LieRingModule.compLieHom W symmetricMatrixLieHom
private local instance trivialDetectionSymmetricLieModule : LieModule ℂ M W :=
  LieModule.compLieHom W symmetricMatrixLieHom

local notation "H" => matrixDiagonalLie (n + 1)
local notation "χ" μ => matrixRowWeight (n + 1) (fun i ↦ ((μ i : ℤ) : ℂ))
local notation "E" => matrixUpperStrictLie (n + 1)

private theorem upperSingle_mem (i j : I) (hij : i < j) : Matrix.single i j (1 : ℂ) ∈ E := by
  rw [matrixUpperStrictLie_mem_iff]
  intro a b hab
  simp only [Matrix.single_apply, ite_eq_right_iff]
  rintro ⟨rfl, rfl⟩
  exact (hij.not_ge hab).elim

private theorem matrixTraceCasimir_of_highest {U : Type*} [AddCommGroup U] [Module ℂ U]
    [LieRingModule M U] [LieModule ℂ M U] [FiniteDimensional ℂ U]
    (μ : I → ℤ) (w : U) (hw : IsHighestWeightVector H E (χ μ) w) :
    matrixTraceCasimir (LieModule.toEnd ℂ M U) w = matrixCasimirValue (fun i ↦ (μ i : ℂ)) • w :=
  matrixTraceCasimir_highest _ _ w
    (fun i ↦ by
      have hd := (LieModule.mem_weightSpace _ _).mp hw.2.1 (matrixDiagonalUnit (n + 1) i)
      change ⁅((matrixDiagonalUnit (n + 1) i : H) : M), w⁆ = _ at hd
      simpa only [LieModule.toEnd_apply_apply, matrixDiagonalUnit_coe, matrixRowWeight_diagonalUnit]
        using hd)
    (fun i j hij ↦ hw.2.2 _ (upperSingle_mem i j hij))

private theorem matrix_lieSpan_eq_top {U : Type*} [AddCommGroup U] [Module ℂ U]
    [LieRingModule M U] [LieModule ℂ M U] [LieModule.IsIrreducible ℂ M U] (w : U) (hw : w ≠ 0) :
    LieSubmodule.lieSpan ℂ M {w} = ⊤ :=
  (eq_bot_or_eq_top _).resolve_left fun he ↦ hw (by
    have hm := LieSubmodule.subset_lieSpan (R := ℂ) (L := M) (show w ∈ ({w} : Set U) by simp)
    simpa [he] using hm)

/-- A constituent above the bound `A+1` must add both boxes to the
first row, whose original length is then `A`. -/
theorem symmetricSquare_highest_above_cap [LieRingModule M V] [LieModule ℂ M V]
    [FiniteDimensional ℂ V]
    [LieModule.IsIrreducible ℂ M V] (η τ : I → ℤ) (A : ℤ)
    (hη : Antitone η) (hcap : η 0 ≤ A) (hτ : A + 1 < τ 0)
    (v : V) (hv : IsHighestWeightVector H E (χ η) v)
    (t : V ⊗[ℂ] W) (ht : IsHighestWeightVector H E (χ τ) t) :
    η 0 = A ∧ ∀ i, τ i = η i + if i = 0 then 2 else 0 := by
  obtain ⟨B, hB, hweight, _⟩ := symmetricSquare_highestWeight_matrix η τ hη v hv.1
    ((LieModule.mem_weightSpace _ _).mp hv.2.1)
    (fun i j hij ↦ hv.2.2 _ (upperSingle_mem i j hij)) t ht
  obtain ⟨i, j, _, h⟩ := symmetricSquare_weight_entries η τ B hB hweight
  have h0 := h 0
  have hi : i = 0 := by split_ifs at h0 <;> omega
  have hj : j = 0 := by split_ifs at h0 <;> omega
  subst i
  subst j
  refine ⟨by simpa using (show η 0 = A by simp at h0; omega), fun i ↦ ?_⟩
  rw [h i]
  split_ifs <;> omega

/-- The scalar of the cross Casimir on a highest-weight constituent of
the symmetric-square tensor product. -/
theorem symmetricSquare_crossCasimir_of_highest [LieRingModule M V] [LieModule ℂ M V]
    [FiniteDimensional ℂ V]
    [LieModule.IsIrreducible ℂ M V]
    {T : Type*} [AddCommGroup T] [Module ℂ T] [LieRingModule M T] [LieModule ℂ M T]
    [FiniteDimensional ℂ T] [LieModule.IsIrreducible ℂ M T]
    (η τ : I → ℤ)
    (v : V) (hv : IsHighestWeightVector H E (χ η) v)
    (u : T) (hu : IsHighestWeightVector H E (χ τ) u)
    (f : T →ₗ⁅ℂ,M⁆ V ⊗[ℂ] W) (x : T) :
    matrixCrossCasimir (LieModule.toEnd ℂ M V) symmetricMatrixLieHom (f x) =
      ((matrixCasimirValue (fun i ↦ (τ i : ℂ)) - matrixCasimirValue (fun i ↦ (η i : ℂ)) -
        (4 + 2 * (n : ℂ))) / 2) • f x := by
  let ρ := LieModule.toEnd ℂ M V
  let σ : M →ₗ⁅ℂ⁆ Module.End ℂ W := symmetricMatrixLieHom
  have hρ : matrixTraceCasimir ρ = matrixCasimirValue (fun i ↦ (η i : ℂ)) • LinearMap.id :=
    LinearMap.ext (matrixTraceCasimir_eq_scalar_of_cyclic v (matrix_lieSpan_eq_top v hv.1) _
      (matrixTraceCasimir_of_highest η v hv))
  have hσ : matrixTraceCasimir σ = (4 + 2 * (n : ℂ)) • LinearMap.id :=
    LinearMap.ext symmetricSquare_traceCasimir
  have hT := matrixTraceCasimir_eq_scalar_of_cyclic u (matrix_lieSpan_eq_top u hu.1) _
    (matrixTraceCasimir_of_highest τ u hu) x
  have hcomm : matrixTraceCasimir (matrixTensorLieHom ρ σ) (f x) =
      f (matrixTraceCasimir (LieModule.toEnd ℂ M T) x) := by
    simp only [matrixTraceCasimir, LinearMap.sum_apply, Module.End.mul_apply, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change ⁅Matrix.single i j (1 : ℂ), ⁅Matrix.single j i (1 : ℂ), f x⁆⁆ =
      f ⁅Matrix.single i j (1 : ℂ), ⁅Matrix.single j i (1 : ℂ), x⁆⁆
    rw [f.map_lie, f.map_lie]
  rw [matrixTraceCasimir_tensor, hρ, hσ, hT, map_smul] at hcomm
  simp only [TensorProduct.map_smul_left, TensorProduct.map_smul_right, TensorProduct.map_id,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply] at hcomm
  linear_combination (norm := module) (1 / 2 : ℂ) • hcomm

/-- On every constituent above the bound `A+1` the cross Casimir acts
by `2A`. The assertion is made for the actual highest-weight embedding. -/
theorem symmetricSquare_crossCasimir_of_highest_above_cap [LieRingModule M V] [LieModule ℂ M V]
    [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ M V]
    {T : Type*} [AddCommGroup T] [Module ℂ T] [LieRingModule M T] [LieModule ℂ M T]
    [FiniteDimensional ℂ T] [LieModule.IsIrreducible ℂ M T]
    (η τ : I → ℤ) (A : ℤ) (hη : Antitone η) (hcap : η 0 ≤ A) (hτ : A + 1 < τ 0)
    (v : V) (hv : IsHighestWeightVector H E (χ η) v)
    (u : T) (hu : IsHighestWeightVector H E (χ τ) u)
    (f : T →ₗ⁅ℂ,M⁆ V ⊗[ℂ] W) (hf : Function.Injective f) (x : T) :
    matrixCrossCasimir (LieModule.toEnd ℂ M V) symmetricMatrixLieHom (f x) =
      (2 * (A : ℂ)) • f x := by
  have ht : IsHighestWeightVector H E (χ τ) (f u) := by
    refine ⟨fun hz ↦ hu.1 (hf (hz.trans f.map_zero.symm)), ?_, ?_⟩
    · exact (LieModule.mem_weightSpace _ _).mpr fun D ↦ by
        change ⁅(D : M), f u⁆ = _
        have h := (LieModule.mem_weightSpace _ _).mp hu.2.1 D
        change ⁅(D : M), u⁆ = _ at h
        rw [← f.map_lie, h, map_smul]
    · intro X hX
      rw [← f.map_lie, hu.2.2 X hX, map_zero]
  obtain ⟨hA, happ⟩ := symmetricSquare_highest_above_cap η τ A hη hcap hτ v hv (f u) ht
  have he : (fun i ↦ (τ i : ℂ)) = fun i ↦ (η i : ℂ) + if i = 0 then 2 else 0 := by
    funext i
    rw [happ i, Int.cast_add]
    split_ifs <;> norm_num
  rw [symmetricSquare_crossCasimir_of_highest η τ v hv u hu f x, he,
    matrixCasimirValue_add_first_two, hA]
  congr 1
  ring

end HighestWeight

/-- The square on a moving real line isolates its diagonal matrix unit in
the cross Casimir. With the convention `symmetricRoot a a = 2 E_aa` the
coefficient of the shifted Casimir is `4(ξ-A)`. -/
theorem movingLineTensorEvaluation_shiftedCasimir {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ρ : M →ₗ⁅ℂ⁆ Module.End ℂ V) (S : Finset I) (a : I) (ha : a ∈ S)
    (φ : V →ₗ[ℂ] E) (w : V) (ξ A : ℤ)
    (hweight : ρ (Matrix.single a a 1) w = (ξ : ℂ) • w) :
    movingLineTensorEvaluation S φ
      ((matrixCrossCasimir ρ symmetricMatrixLieHom -
        (2 * (A : ℂ)) • (LinearMap.id : Module.End ℂ (V ⊗[ℂ] W)) : Module.End ℂ (V ⊗[ℂ] W))
        (w ⊗ₜ[ℂ] symmetricRoot a a)) = (4 * ((ξ : ℂ) - (A : ℂ))) • φ w := by
  classical
  have hσ (i j : I) : symmetricMatrixLieHom (Matrix.single j i 1) (symmetricRoot a a) =
      if i = a then (2 : ℂ) • symmetricRoot j a else 0 := single_action_square i j a
  have hsum : movingLineTensorEvaluation S φ
      (matrixCrossCasimir ρ symmetricMatrixLieHom (w ⊗ₜ[ℂ] symmetricRoot a a)) =
        (4 : ℂ) • φ (ρ (Matrix.single a a 1) w) := by
    simp only [matrixCrossCasimir, LinearMap.sum_apply, TensorProduct.map_tmul, map_sum, hσ]
    have he (i j : I) : movingLineTensorEvaluation S φ
        (ρ (Matrix.single i j 1) w ⊗ₜ[ℂ] (if i = a then (2 : ℂ) • symmetricRoot j a else 0)) =
        if i = a then if j = a then (4 : ℂ) • φ (ρ (Matrix.single i j 1) w) else 0 else 0 := by
      by_cases hi : i = a
      · rw [if_pos hi, if_pos hi, TensorProduct.tmul_smul, map_smul,
          movingLineTensorEvaluation_tmul, diagonal_symmetricRoot]
        by_cases hj : j = a <;> simp [hj, ha, smul_smul] <;> norm_num
      · simp [hi]
    simp [he]
  rw [LinearMap.sub_apply, map_sub, hsum, hweight, map_smul, LinearMap.smul_apply,
    LinearMap.id_apply, map_smul, movingLineTensorEvaluation_tmul, diagonal_symmetricRoot]
  simp only [ha, true_and, if_true, smul_smul, ← sub_smul]
  congr 1
  ring

/-- The moving-line parity guarantees that the evaluation after subtraction
of the Cartan-component scalar is nonzero. -/
theorem movingLineTensorEvaluation_shiftedCasimir_ne_zero {E : Type*}
    [AddCommGroup E] [Module ℂ E]
    (ρ : M →ₗ⁅ℂ⁆ Module.End ℂ V) (S : Finset I) (a : I) (ha : a ∈ S)
    (φ : V →ₗ[ℂ] E) (w : V) (ξ A : ℤ)
    (hweight : ρ (Matrix.single a a 1) w = (ξ : ℂ) • w)
    (hφ : φ w ≠ 0) (hparity : ξ % 2 ≠ A % 2) :
    movingLineTensorEvaluation S φ
      ((matrixCrossCasimir ρ symmetricMatrixLieHom -
        (2 * (A : ℂ)) • (LinearMap.id : Module.End ℂ (V ⊗[ℂ] W)) : Module.End ℂ (V ⊗[ℂ] W))
        (w ⊗ₜ[ℂ] symmetricRoot a a)) ≠ 0 := by
  rw [movingLineTensorEvaluation_shiftedCasimir ρ S a ha φ w ξ A hweight]
  have hs := trivial_line_detection_coefficient_ne_zero hparity
    (show (2 : ℂ) ≠ 0 by norm_num) (show (1 : ℂ) ≠ 0 by norm_num)
  exact smul_ne_zero (by simpa using hs) hφ

end ClassicalFPP.SectionFour
