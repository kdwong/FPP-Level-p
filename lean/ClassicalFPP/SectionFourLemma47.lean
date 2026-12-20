import ClassicalFPP.SectionFourLemma44Statement
import ClassicalFPP.SectionFourPlateauBlocks
import ClassicalFPP.SectionFourLemma47Weights
import ClassicalFPP.SectionFourLemma47Pieri
import ClassicalFPP.SectionFourLemma47Dominance
import ClassicalFPP.SectionFourLemma47Multiplicity
import Mathlib.Data.Fin.Tuple.Sort

/-! The enlarged weight of Lemma 4.7 and its compact restriction in
coordinates. The central inducing assertion is taken from Lemma 4.4. -/

noncomputable section
open Langlands.RealCoveringGroups
open scoped Classical TensorProduct

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The matched plateau planes have degree `2γ+1`. -/
def plateauPlaneDegree {n : ℕ} (μ : Fin n → ℤ) (p : ℕ)
    (i : Fin (retainedNegativeCount μ p)) : ℕ :=
  2 * (pairPosition μ p i - (i.val + 1)) + 2 + pairParity μ p i

private theorem pairPosition_ge_index {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (p : ℕ)
    (i : Fin (retainedNegativeCount μ p)) : i.val + 1 ≤ pairPosition μ p i := by
  have h (r : ℕ) (hr : r < retainedNegativeCount μ p) :
      r + 1 ≤ pairPosition μ p ⟨r, hr⟩ := by
    induction r with
    | zero => exact (pairPosition_bounds μ hμ p ⟨0, hr⟩).1
    | succ r ih =>
      have hlt : r < retainedNegativeCount μ p := by omega
      have hstrict := pairPosition_strictMono μ hμ p
        (show (⟨r, hlt⟩ : Fin (retainedNegativeCount μ p)) < ⟨r + 1, hr⟩ from Nat.lt_succ_self _)
      have := ih hlt
      omega
  exact h i.val i.isLt

theorem plateauPlaneDegree_eq {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (p : ℕ)
    (i : Fin (retainedNegativeCount μ p)) :
    (plateauPlaneDegree μ p i : ℝ) = 2 * pairContent μ p i + 1 := by
  have hi := pairPosition_ge_index μ hμ p i
  simp only [plateauPlaneDegree, pairContent, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sub hi]
  push_cast
  ring

/-- The original planes followed by the planes contributed by the matched
plateau sites. The order here labels the factors. -/
def enlargedPlaneDegrees {n : ℕ} (μ : Fin n → ℤ) (p s : ℕ) :
    Fin (s + retainedNegativeCount μ p) → ℕ :=
  (Sum.elim (fun _ : Fin s ↦ 2) (plateauPlaneDegree μ p)) ∘ finSumFinEquiv.symm

theorem enlargedPlaneDegrees_ge_two {n : ℕ} (μ : Fin n → ℤ) (p s : ℕ)
    (i : Fin (s + retainedNegativeCount μ p)) : 2 ≤ enlargedPlaneDegrees μ p s i := by
  simp only [enlargedPlaneDegrees, Function.comp_apply]
  cases finSumFinEquiv.symm i with
  | inl _ => exact le_rfl
  | inr i => simp only [Sum.elim_inr, plateauPlaneDegree]; omega

namespace EnlargedCompactWeight

variable {R j b m : ℕ}

/-- The number of coordinates in a product weight. -/
def coordinateEquiv (R j b m : ℕ) : Coordinates R j b m ≃ Fin (m + 2 * R + j + b) :=
  (Equiv.sumCongr finSumFinEquiv ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin m))).trans
    finSumFinEquiv)).trans (finSumFinEquiv.trans (finCongr (by omega)))

/-- The dominant rearrangement of a product weight. In the original
weight this is `(A^(m+R+j), (A-1)^b, A-k₁, …, A-k_R)` with the
plane degrees in increasing order. -/
def dominantRow (w : EnlargedCompactWeight R j b m) : Fin (m + 2 * R + j + b) → ℤ :=
  let f := w.row ∘ (coordinateEquiv R j b m).symm
  f ∘ Tuple.sort (fun i ↦ -f i)

theorem dominantRow_antitone (w : EnlargedCompactWeight R j b m) :
    Antitone w.dominantRow := by
  intro i l hil
  exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun x ↦
    -w.row ((coordinateEquiv R j b m).symm x)) hil)

theorem dominantRow_trace (w : EnlargedCompactWeight R j b m) :
    (∑ i, w.dominantRow i) = w.trace := by
  let e := (Tuple.sort (fun i ↦ -w.row ((coordinateEquiv R j b m).symm i))).trans
    (coordinateEquiv R j b m).symm
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

theorem original_dominantRow_le (A : ℤ) (k : Fin R → ℕ) :
    ∀ i, (original (j := j) (b := b) (m := m) A k).dominantRow i ≤ A := by
  have h : ∀ x, (original (j := j) (b := b) (m := m) A k).row x ≤ A := by
    rintro ((x | x) | ((x | x) | x)) <;> simp [original, row]
  exact fun i ↦ h _

end EnlargedCompactWeight

section Restriction

open EnlargedCompactWeight

variable {r R j b m : ℕ}
local notation "I" => Fin (r + 1)
local notation "M" => Matrix I I ℂ
local notation "W" => symmetricMatrices I
local instance : LieRingModule M W := LieRingModule.compLieHom W symmetricMatrixLieHom
local instance : LieModule ℂ M W := LieModule.compLieHom W symmetricMatrixLieHom

/-- An occurring diagonal weight of a finite-dimensional general linear
representation. -/
def HasDiagonalWeight (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule M V]
    [LieModule ℂ M V] (β : I → ℤ) : Prop :=
  ∃ z : V, z ≠ 0 ∧ ∀ H : matrixDiagonalLie (r + 1),
    ⁅(H : M), z⁆ = matrixRowWeight (r + 1) (fun i ↦ (β i : ℂ)) H • z

theorem lemma47_upperSingle_mem (i l : I) (hil : i < l) :
    Matrix.single i l (1 : ℂ) ∈ matrixUpperStrictLie (r + 1) := by
  rw [matrixUpperStrictLie_mem_iff]
  intro x y hxy
  simp only [Matrix.single_apply, ite_eq_right_iff]
  rintro ⟨rfl, rfl⟩
  exact (not_le_of_gt hil hxy).elim

theorem lemma47_productWeight_bounds
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule M V] [LieModule ℂ M V]
    [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ M V]
    (μ : I → ℤ) (v : V)
    (hv : IsHighestWeightVector (matrixDiagonalLie (r + 1)) (matrixUpperStrictLie (r + 1))
      (matrixRowWeight (r + 1) (fun i ↦ (μ i : ℂ))) v)
    (A B : ℤ) (hμ : ∀ i, μ i ≤ A) (hpair : ∀ x y, x ≠ y → μ x + μ y ≤ B)
    (w : EnlargedCompactWeight R j b m) (e : Coordinates R j b m ≃ I)
    (hw : HasDiagonalWeight V (fun i ↦ w.row (e.symm i))) :
    w.trace = ∑ i, μ i ∧ (∀ i, w.row i ≤ A) ∧
      ∀ i l, i ≠ l → w.row i + w.row l ≤ B := by
  obtain ⟨z, hz, hzD⟩ := hw
  have hvD (H : matrixDiagonalLie (r + 1)) :
      ⁅(H : M), v⁆ = matrixRowWeight (r + 1) (fun i ↦ (μ i : ℂ)) H • v :=
    (LieModule.mem_weightSpace _ _).mp hv.2.1 H
  have hvE (i l : I) (hil : i < l) : ⁅Matrix.single i l (1 : ℂ), v⁆ = 0 :=
    hv.2.2 _ (lemma47_upperSingle_mem i l hil)
  obtain ⟨ht, htop, hp⟩ := matrix_weight_bounds_of_diagonal_inequalities μ
    (fun i ↦ w.row (e.symm i)) A B
    (fun π a ↦ matrix_weight_permuted_diagonal_le μ _ v hv.1 z hz hvD hvE hzD π a) hμ hpair
  have hs : w.trace = ∑ i, w.row (e.symm i) :=
    Fintype.sum_equiv e _ _ (fun i ↦ by rw [e.symm_apply_apply])
  exact ⟨hs.trans ht, fun i ↦ by simpa using htop (e i),
    fun i l hne ↦ by simpa using hp (e i) (e l) (fun h ↦ hne (e.injective h))⟩

/-- A compatible product weight occurring on the original compact type is
the original product weight itself. -/
theorem lemma47_source_product_weight
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule M V] [LieModule ℂ M V]
    [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ M V]
    (A : ℤ) (k : Fin R → ℕ)
    (e₀ : Coordinates R j b m ≃ I)
    (μ : I → ℤ) (hμ : ∀ i, μ i = (original A k).row (e₀.symm i))
    (v : V) (hv : IsHighestWeightVector (matrixDiagonalLie (r + 1)) (matrixUpperStrictLie (r + 1))
      (matrixRowWeight (r + 1) (fun i ↦ (μ i : ℂ))) v)
    (w : EnlargedCompactWeight R j b m) (hfit : w.Compatible A k) (e : Coordinates R j b m ≃ I)
    (hw : HasDiagonalWeight V (fun i ↦ w.row (e.symm i))) :
    w = original A k := by
  have hle (i : I) : μ i ≤ A := by
    rw [hμ]
    rcases e₀.symm i with ((x | x) | ((x | x) | x)) <;> simp [original, row]
  have htrace : (∑ i, μ i) = (original A k : EnlargedCompactWeight R j b m).trace :=
    Fintype.sum_equiv e₀.symm _ _ hμ
  obtain ⟨ht, htop, _⟩ := lemma47_productWeight_bounds μ v hv A (2 * A) hle
    (fun i l _ ↦ by have := hle i; have := hle l; omega) w e hw
  exact w.eq_original_of_upper_bound A k hfit htop (ht.trans htrace)

/-- The surviving source product weight is extremal. Its common diagonal
weight space in the original compact type is one-dimensional. -/
theorem lemma47_source_extremal_weight
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule M V] [LieModule ℂ M V]
    [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ M V]
    (A : ℤ) (k : Fin R → ℕ)
    (e₀ e : Coordinates R j b m ≃ I)
    (μ : I → ℤ) (hμ : ∀ i, μ i = (original A k).row (e₀.symm i))
    (v : V) (hv : IsHighestWeightVector (matrixDiagonalLie (r + 1)) (matrixUpperStrictLie (r + 1))
      (matrixRowWeight (r + 1) (fun i ↦ (μ i : ℂ))) v) :
    Module.finrank ℂ (LieModule.weightSpace V
      (matrixRowWeight (r + 1)
        (fun i ↦ ((original A k).row (e.symm i) : ℂ)) :
        matrixDiagonalLie (r + 1) → ℂ)) = 1 := by
  let π := e.symm.trans e₀
  have hrow :
      (matrixRowWeight (r + 1) (fun i ↦ (μ i : ℂ))).comp (matrixDiagonalPermute (r + 1) π) =
        matrixRowWeight (r + 1) (fun i ↦ ((original A k).row (e.symm i) : ℂ)) := by
    ext H
    change (∑ i, (μ i : ℂ) * (matrixDiagonalPermute (r + 1) π H).val i i) =
      ∑ i, ((original A k).row (e.symm i) : ℂ) * H.val i i
    simp only [matrixDiagonalPermute_diagonal]
    refine Fintype.sum_equiv π.symm _ _ (fun i ↦ ?_)
    rw [hμ]
    simp [π]
  rw [← hrow]
  exact matrix_extremal_weight_finrank_one _ v hv.1
    (fun H ↦ (LieModule.mem_weightSpace _ _).mp hv.2.1 H)
    (fun i l hil ↦ hv.2.2 _ (lemma47_upperSingle_mem i l hil)) π

/-- For a highest constituent of the symmetric-square tensor product
whose entries are all at most `A+1`, every compatible product weight is
one of the two types of single changes in Lemma 4.7. -/
theorem lemma47_target_product_weight
    {V T : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule M V] [LieModule ℂ M V]
    [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ M V]
    [AddCommGroup T] [Module ℂ T] [LieRingModule M T] [LieModule ℂ M T]
    [FiniteDimensional ℂ T] [LieModule.IsIrreducible ℂ M T]
    (A : ℤ) (k : Fin R → ℕ)
    (e₀ : Coordinates R j b m ≃ I)
    (μ ν : I → ℤ) (hμ : ∀ i, μ i = (original A k).row (e₀.symm i))
    (hμdom : Antitone μ) (hνdom : Antitone ν) (hcap : ∀ i, ν i ≤ A + 1)
    (v : V) (hv : IsHighestWeightVector (matrixDiagonalLie (r + 1)) (matrixUpperStrictLie (r + 1))
      (matrixRowWeight (r + 1) (fun i ↦ (μ i : ℂ))) v)
    (t : V ⊗[ℂ] W) (ht : IsHighestWeightVector (matrixDiagonalLie (r + 1))
      (matrixUpperStrictLie (r + 1)) (matrixRowWeight (r + 1) (fun i ↦ (ν i : ℂ))) t)
    (u : T) (hu : IsHighestWeightVector (matrixDiagonalLie (r + 1)) (matrixUpperStrictLie (r + 1))
      (matrixRowWeight (r + 1) (fun i ↦ (ν i : ℂ))) u)
    (w : EnlargedCompactWeight R j b m) (hfit : w.Compatible A k) (e : Coordinates R j b m ≃ I)
    (hw : HasDiagonalWeight T (fun i ↦ w.row (e.symm i))) :
    w.RaisedOnce A k := by
  have hle (i : I) : μ i ≤ A := by
    rw [hμ]
    rcases e₀.symm i with ((x | x) | ((x | x) | x)) <;> simp [original, row]
  have htrace : (∑ i, μ i) = (original A k : EnlargedCompactWeight R j b m).trace :=
    Fintype.sum_equiv e₀.symm _ _ hμ
  have hvD (H : matrixDiagonalLie (r + 1)) :
      ⁅(H : M), v⁆ = matrixRowWeight (r + 1) (fun i ↦ (μ i : ℂ)) H • v :=
    (LieModule.mem_weightSpace _ _).mp hv.2.1 H
  have hvE (i l : I) (hil : i < l) : ⁅Matrix.single i l (1 : ℂ), v⁆ = 0 :=
    hv.2.2 _ (lemma47_upperSingle_mem i l hil)
  obtain ⟨C, hC, hweight, hflat⟩ :=
    symmetricSquare_highestWeight_matrix μ ν hμdom v hv.1 hvD hvE t ht
  obtain ⟨ht', hp⟩ := symmetricSquare_highestWeight_bounds A μ ν hle hνdom hcap C hC hweight hflat
  obtain ⟨htw, hwcap, hwp⟩ := lemma47_productWeight_bounds ν u hu (A + 1) (2 * A + 1) hcap hp w e hw
  exact w.raisedOnce_of_upper_bounds A k hfit hwcap hwp
    (htw.trans (ht'.trans (congrArg (· + 2) htrace)))

end Restriction

/-- The choices in Lemmas 4.4 and 4.6 supply the data for the enlarged
weight. The same oriented central weight retains its prescribed
ordinary quotient assertion, and the plateau is chosen from the original
dominant weight. -/
theorem lemma47_enlarged_data (h44 : Lemma44Statement)
    {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) :
    ∃ (s j b : ℕ) (η : Fin (centralRank μ) → ℤ),
      (η = centralWeight μ ∨ η = dualWeight (centralWeight μ)) ∧
      ∃ (hη : Antitone η) (hlen : 2 * s + j + b = centralRank μ)
        (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1),
        CentralNormalInductionStatement η hη hlen hform ∧
        ∃ p : ℕ, IsUpperPlateau μ p ∧ IsPlateauContentNormalForm μ p ∧
          ∀ i, 2 ≤ enlargedPlaneDegrees μ p s i := by
  obtain ⟨⟨s, j, b, η, horient, hη, hlen, hform, hInd⟩, _, _⟩ := h44 n μ hμ
  obtain ⟨p, hp, hnormal⟩ := exists_plateau_normal_form μ hμ
  exact ⟨s, j, b, η, horient, hη, hlen, hform, hInd, p, hp, hnormal,
    enlargedPlaneDegrees_ge_two μ p s⟩

end ClassicalFPP.SectionFour

