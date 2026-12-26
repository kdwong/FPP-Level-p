import ClassicalFPP.PairedSymplecticSplitCentralizerSupport

/-! The converse paired compact centralizer decomposition over every real algebra. -/

noncomputable section
open Matrix

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 700000

namespace ClassicalFPP

variable {I Z R : Type*} [Fintype I] [DecidableEq I]
  [Fintype Z] [DecidableEq Z] [CommRing R] [Algebra ℝ R]

/-- The full compact block centralizer has paired line and residual blocks.
The line block has no entries joining different labelled quaternionic lines. -/
theorem pairedSymplecticCompactCentralizer_decomposition
    (d : I → ℝ) (hd : ∀ i, d i ≠ 0) (hreg : Function.Injective (fun i ↦ d i ^ 2))
    (A : Matrix ((I ⊕ I) ⊕ Z) ((I ⊕ I) ⊕ Z) R) (N : Matrix (I ⊕ I) (I ⊕ I) R)
    (hX : Commute (Matrix.fromBlocks A 0 0 N)
      (pairedWeightedSplitBlock (Z := Z) (symplecticLineWeightMatrix (fun i ↦ algebraMap ℝ R (d i)))
        (symplecticSignMatrix I R))) :
    ∃ (L : Matrix (I ⊕ I) (I ⊕ I) R) (T : Matrix Z Z R),
      Matrix.fromBlocks A 0 0 N = pairedCompactBlock L T (symplecticSignMatrix I R) ∧
        ∀ i j, Sum.elim id id i ≠ Sum.elim id id j → L i j = 0 := by
  let X := Matrix.fromBlocks A 0 0 N
  let L := A.toBlocks₁₁
  let T := A.toBlocks₂₂
  let W := symplecticLineWeightMatrix (fun i ↦ algebraMap ℝ R (d i))
  let D := symplecticSignMatrix I R
  let label : I ⊕ I → I := Sum.elim id id
  have hs := pairedSymplecticSplit_centralizer_support (Z := Z) d X hX
  have hc (u : I ⊕ I) (z : Z) : A (.inl u) (.inr z) = 0 := by
    apply hs (.inl (.inl u)) (.inl (.inr z))
    cases u <;> change d _ ^ 2 ≠ 0 <;> exact pow_ne_zero 2 (hd _)
  have hc' (z : Z) (u : I ⊕ I) : A (.inr z) (.inl u) = 0 := by
    apply hs (.inl (.inr z)) (.inl (.inl u))
    cases u <;> change 0 ≠ d _ ^ 2 <;> exact (pow_ne_zero 2 (hd _)).symm
  have hA : A = Matrix.fromBlocks L 0 0 T := by
    ext (u | z) (v | w)
    · rfl
    · exact hc u w
    · exact hc' z v
    · rfl
  have hL (u v : I ⊕ I) (huv : label u ≠ label v) : L u v = 0 := by
    apply hs (.inl (.inl u)) (.inl (.inl v))
    cases u <;> cases v <;> exact hreg.ne huv
  have hwentry (u : I ⊕ I) :
      Sum.elim (fun i ↦ algebraMap ℝ R (d i)) (fun i ↦ algebraMap ℝ R (d i)) u =
        algebraMap ℝ R (d (label u)) := by cases u <;> rfl
  have hLW : L * W = W * L := by
    ext u v
    simp only [W, symplecticLineWeightMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [hwentry, hwentry]
    by_cases huv : label u = label v
    · rw [huv]
      exact mul_comm _ _
    · rw [hL u v huv]
      simp
  have cancelW {U V : Matrix (I ⊕ I) (I ⊕ I) R} (h : W * U = W * V) : U = V := by
    ext u v
    have hh := congrArg (fun M : Matrix (I ⊕ I) (I ⊕ I) R ↦ M u v) h
    simp only [W, symplecticLineWeightMatrix, Matrix.diagonal_mul] at hh
    rw [hwentry] at hh
    have hu : IsUnit (algebraMap ℝ R (d (label u))) :=
      (isUnit_iff_ne_zero.mpr (hd (label u))).map (algebraMap ℝ R)
    exact hu.mul_left_cancel hh
  have htr : L * (W * D) = (W * D) * N := by
    have hh := congrArg (fun M : Matrix (((I ⊕ I) ⊕ Z) ⊕ (I ⊕ I))
      (((I ⊕ I) ⊕ Z) ⊕ (I ⊕ I)) R ↦ M.toBlocks₁₂.toRows₁) hX.eq
    rw [hA] at hh
    simpa only [pairedWeightedSplitBlock, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
      Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul,
      Matrix.toBlocks_fromBlocks₁₂, Matrix.toRows₁_fromRows] using hh
  have hLD : L * D = D * N := cancelW (by
    calc
      _ = (L * W) * D := by rw [hLW, Matrix.mul_assoc]
      _ = L * (W * D) := Matrix.mul_assoc _ _ _
      _ = (W * D) * N := htr
      _ = _ := Matrix.mul_assoc _ _ _)
  have hN : N = D * L * D := by
    symm
    calc
      _ = D * (L * D) := Matrix.mul_assoc _ _ _
      _ = D * (D * N) := congrArg (D * ·) hLD
      _ = (D * D) * N := (Matrix.mul_assoc _ _ _).symm
      _ = N := by rw [symplecticSignMatrix_square, Matrix.one_mul]
  exact ⟨L, T, by rw [pairedCompactBlock, hA, hN], hL⟩

end ClassicalFPP
