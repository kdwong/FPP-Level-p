import ClassicalFPP.SplitCompactCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexMatrixRealification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactSymplecticLogarithm
import Mathlib.LinearAlgebra.UnitaryGroup

/-! The compact centralizer of the split element in the enlarged
symplectic datum, including its zero eigenspace. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

/-- A unitary matrix commutes, after realification, with the split
diagonal with weights `d` and `-d` precisely when it respects the
eigenspaces of `d` and is real off the zero eigenspace. The matrix
criterion itself holds for arbitrary complex matrices. -/
theorem lemma47_realification_commutes_split_iff
    {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℝ) (hd : ∀ i, 0 ≤ d i) (U : Matrix I I ℂ) :
    Commute (complexMatrixRealification U)
        (Matrix.diagonal (OrdinaryInduction.splitDiagonalWeights (R := ℝ) d)) ↔
      (∀ i j, d i ≠ d j → U i j = 0) ∧
      (∀ i j, d i ≠ 0 ∨ d j ≠ 0 → (U i j).im = 0) := by
  have eqs :
      Commute (complexMatrixRealification U)
          (Matrix.diagonal (OrdinaryInduction.splitDiagonalWeights (R := ℝ) d)) ↔
        (∀ i j, (U i j).re * d j = d i * (U i j).re) ∧
        (∀ i j, (U i j).im * (-d j) = d i * (U i j).im) := by
    constructor
    · intro h
      simp only [Commute, SemiconjBy] at h
      constructor
      · intro i j
        have he := congrArg (fun X : Matrix (I ⊕ I) (I ⊕ I) ℝ ↦
          X (.inl i) (.inl j)) h
        simpa [complexMatrixRealification, OrdinaryInduction.splitDiagonalWeights] using he
      · intro i j
        have he := congrArg (fun X : Matrix (I ⊕ I) (I ⊕ I) ℝ ↦
          X (.inl i) (.inr j)) h
        simp [complexMatrixRealification, OrdinaryInduction.splitDiagonalWeights] at he
        linarith
    · rintro ⟨hre, him⟩
      simp only [Commute, SemiconjBy]
      ext (i | i) (j | j) <;>
        simp [complexMatrixRealification, OrdinaryInduction.splitDiagonalWeights] <;>
        first | exact hre i j | linarith [hre i j] | linarith [him i j]
  rw [eqs]
  constructor
  · rintro ⟨hre, him⟩
    have him0 (i j : I) (h : d i ≠ 0 ∨ d j ≠ 0) : (U i j).im = 0 := by
      have hd0 : d i + d j ≠ 0 := by
        have hi := hd i
        have hj := hd j
        intro hsum
        rcases h with hi' | hj'
        · exact hi' (by linarith)
        · exact hj' (by linarith)
      have hzero : (d i + d j) * (U i j).im = 0 := by
        linear_combination -(him i j)
      exact (mul_eq_zero.mp hzero).resolve_left hd0
    refine ⟨?_, him0⟩
    intro i j hij
    apply Complex.ext
    · have he : (d i - d j) * (U i j).re = 0 := by linear_combination -(hre i j)
      exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hij)
    · apply him0
      by_cases h : d i = 0
      · exact Or.inr (fun he ↦ hij (h.trans he.symm))
      · exact Or.inl h
  · rintro ⟨hre, him⟩
    constructor
    · intro i j
      by_cases h : d i = d j
      · rw [h, mul_comm]
      · simp [hre i j h]
    · intro i j
      by_cases h : d i ≠ 0 ∨ d j ≠ 0
      · simp [him i j h]
      · push Not at h
        simp [h.1, h.2]

/-- In coordinates indexed by the split blocks, the realified compact
centralizer consists of block diagonal matrices. Its blocks are
unitary, with real entries on the nonzero split blocks. -/
theorem lemma47_unitary_split_blocks
    {J : Type*} [Fintype J] [DecidableEq J]
    (I : J → Type*) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (d : J → ℝ) (hd : ∀ j, 0 ≤ d j) (hinj : Function.Injective d)
    (U : Matrix.unitaryGroup (Sigma I) ℂ) :
    Commute (complexMatrixRealification U.val)
        (Matrix.diagonal (OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (fun i : Sigma I ↦ d i.1))) ↔
      ∃ B : ∀ j, Matrix.unitaryGroup (I j) ℂ,
        U.val = Matrix.blockDiagonal' (fun j ↦ (B j).val) ∧
          ∀ j, d j ≠ 0 → ∀ x y, ((B j).val x y).im = 0 := by
  classical
  refine (lemma47_realification_commutes_split_iff (I := Sigma I)
    (fun i ↦ d i.1) (fun i ↦ hd i.1) U.val).trans ?_
  constructor
  · rintro ⟨hoff, him⟩
    let B (j : J) : Matrix (I j) (I j) ℂ := fun x y ↦ U.val ⟨j, x⟩ ⟨j, y⟩
    have hB : U.val = Matrix.blockDiagonal' B := by
      ext ⟨i, x⟩ ⟨j, y⟩
      by_cases h : i = j
      · subst j
        simp [B]
      · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
        exact hoff _ _ (fun he ↦ h (hinj he))
    have hunitary (j : J) : B j ∈ Matrix.unitaryGroup (I j) ℂ := by
      have h := Matrix.mem_unitaryGroup_iff'.mp U.property
      rw [Matrix.star_eq_conjTranspose] at h
      rw [hB, Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul,
        ← Matrix.blockDiagonal'_one, Matrix.blockDiagonal'_inj] at h
      exact Matrix.mem_unitaryGroup_iff'.mpr (congrFun h j)
    exact ⟨fun j ↦ ⟨B j, hunitary j⟩, hB, fun j hj x y ↦ him _ _ (Or.inl hj)⟩
  · rintro ⟨B, hB, him⟩
    constructor
    · rintro ⟨i, x⟩ ⟨j, y⟩ hij
      rw [hB, Matrix.blockDiagonal'_apply_ne _ _ _ (fun he ↦ hij (congrArg d he))]
    · rintro ⟨i, x⟩ ⟨j, y⟩ hij
      by_cases h : i = j
      · subst j
        rw [hB, Matrix.blockDiagonal'_apply_eq]
        exact him i (hij.elim id id) x y
      · simp [hB, Matrix.blockDiagonal'_apply_ne _ _ _ h]

/-- The real points in a unitary block are the orthogonal group. -/
theorem lemma47_real_unitary_block_orthogonal
    {I : Type*} [Fintype I] [DecidableEq I] (U : Matrix.unitaryGroup I ℂ)
    (hreal : ∀ i j, (U.val i j).im = 0) :
    U.val.map Complex.re ∈ Matrix.orthogonalGroup I ℝ := by
  let B := U.val.map Complex.re
  have hB : B.map Complex.ofReal = U.val := by
    ext i j
    apply Complex.ext
    · simp [B]
    · simp [B, hreal i j]
  have hstar : (B.map Complex.ofReal).conjTranspose = B.transpose.map Complex.ofReal := by
    ext i j
    simp
  apply (Matrix.mem_orthogonalGroup_iff' I ℝ).mpr
  have hu := Matrix.mem_unitaryGroup_iff'.mp U.property
  rw [Matrix.star_eq_conjTranspose, ← hB, hstar] at hu
  let f : Matrix I I ℝ →+* Matrix I I ℂ := Complex.ofRealHom.mapMatrix
  change f B.transpose * f B = 1 at hu
  rw [← map_mul, ← map_one f] at hu
  apply Matrix.ext
  intro i j
  have hi := congrArg (fun U : Matrix I I ℂ ↦ (U i j).re) hu
  simpa [f] using hi

/-- The block description inside the actual maximal compact subgroup
of the real symplectic group. -/
theorem lemma47_actual_compact_split_blocks
    {J : Type*} [Fintype J] [DecidableEq J]
    (I : J → Type*) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (d : J → ℝ) (hd : ∀ j, 0 ≤ d j) (hinj : Function.Injective d)
    (g : symplecticOrthogonalSubgroup (Sigma I)) :
    Commute g.val.val
        (Matrix.diagonal (OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (fun i : Sigma I ↦ d i.1))) ↔
      ∃ B : ∀ j, Matrix.unitaryGroup (I j) ℂ,
        g.val.val = complexMatrixRealification (Matrix.blockDiagonal' (fun j ↦ (B j).val)) ∧
          ∀ j, d j ≠ 0 → ∀ x y, ((B j).val x y).im = 0 := by
  let X := symplecticOrthogonalComplexMatrix g
  have hX : complexMatrixRealification X = g.val.val :=
    complexMatrixRealification_symplecticOrthogonalComplexMatrix g
  have hu : X ∈ Matrix.unitaryGroup (Sigma I) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    apply complexMatrixRealification_injective
    change complexMatrixRealification (star X * X) = complexMatrixRealification 1
    rw [map_mul, map_one, complexMatrixRealification_star, hX]
    exact (Matrix.mem_orthogonalGroup_iff' _ _).mp g.property
  let U : Matrix.unitaryGroup (Sigma I) ℂ := ⟨X, hu⟩
  rw [← hX]
  refine (lemma47_unitary_split_blocks I d hd hinj U).trans ?_
  constructor
  · rintro ⟨B, hB, hr⟩
    exact ⟨B, congrArg complexMatrixRealification hB, hr⟩
  · rintro ⟨B, hB, hr⟩
    exact ⟨B, complexMatrixRealification_injective hB, hr⟩

end ClassicalFPP.SectionFour

