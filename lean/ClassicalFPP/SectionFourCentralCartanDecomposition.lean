import ClassicalFPP.SectionFourCentralComplexSplitCentralizer

/-! Decomposition of the diagonal weights of the actual central Cartan
under the paired-axis involution. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

/-- The component of a complex diagonal function fixed by the
paired-axis involution. -/
def centralInvariantComponent (v : Fin n → ℂ) (i : Fin n) : ℂ :=
  (v i + v (centralPairedAxes s hs i)) / 2

/-- The component of a complex diagonal function negated by the
paired-axis involution. -/
def centralAntiComponent (v : Fin n → ℂ) (i : Fin n) : ℂ :=
  (v i - v (centralPairedAxes s hs i)) / 2

theorem centralInvariantComponent_paired (v : Fin n → ℂ) (i : Fin n) :
    centralInvariantComponent s hs v (centralPairedAxes s hs i) =
      centralInvariantComponent s hs v i := by
  have h : centralPairedAxes s hs (centralPairedAxes s hs i) = i :=
    (centralPairedAxes s hs).left_inv i
  simp only [centralInvariantComponent, h]
  ring

theorem centralAntiComponent_paired (v : Fin n → ℂ) (i : Fin n) :
    centralAntiComponent s hs v (centralPairedAxes s hs i) =
      -centralAntiComponent s hs v i := by
  have h : centralPairedAxes s hs (centralPairedAxes s hs i) = i :=
    (centralPairedAxes s hs).left_inv i
  simp only [centralAntiComponent, h]
  ring

theorem centralComponents_add (v : Fin n → ℂ) (i : Fin n) :
    centralInvariantComponent s hs v i + centralAntiComponent s hs v i = v i := by
  dsimp [centralInvariantComponent, centralAntiComponent]
  ring

private def centralInvariantReal (v : Fin n → ℂ) : centralSplitFunctions s hs :=
  ⟨fun i ↦ (centralInvariantComponent s hs v i).re,
    fun i ↦ congrArg Complex.re (centralInvariantComponent_paired s hs v i)⟩

private def centralInvariantImag (v : Fin n → ℂ) : centralSplitFunctions s hs :=
  ⟨fun i ↦ (centralInvariantComponent s hs v i).im,
    fun i ↦ congrArg Complex.im (centralInvariantComponent_paired s hs v i)⟩

/-- The element with the invariant part of a complex diagonal weight. -/
def centralInvariantLift (v : Fin n → ℂ) :
    ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ :=
  ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs (centralInvariantReal s hs v)) +
    Complex.I • ((1 : ℂ) ⊗ₜ[ℝ]
      centralRealSplitLinear s hs (centralInvariantImag s hs v))

theorem centralInvariantLift_mem_splitSpan (v : Fin n → ℂ) :
    centralInvariantLift s hs v ∈ centralComplexSplitSpan s hs := by
  change _ + Complex.I • _ ∈ centralComplexSplitSpan s hs
  apply Submodule.add_mem
  · apply Submodule.subset_span
    exact ⟨centralInvariantReal s hs v, rfl⟩
  · apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨centralInvariantImag s hs v, rfl⟩

/-- The split lift has the invariant diagonal coordinates. -/
theorem centralInvariantLift_coordinates (v : Fin n → ℂ) :
    (centralCommonCoordinates s hs (centralInvariantLift s hs v)).val =
      Matrix.diagonal (nativeSignedDiagonal (centralInvariantComponent s hs v)) := by
  unfold centralInvariantLift
  rw [map_add, map_smul]
  change (centralCommonCoordinates s hs
      ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs (centralInvariantReal s hs v))).val +
    Complex.I • (centralCommonCoordinates s hs
      ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs (centralInvariantImag s hs v))).val = _
  rw [centralCommonCoordinates_realSplit, centralCommonCoordinates_realSplit]
  simp only [Matrix.diagonal_neg, Matrix.fromBlocks_diagonal]
  rw [← Matrix.diagonal_smul, Matrix.diagonal_add]
  congr 1
  funext k
  rcases k with i | i
  · change ((centralInvariantComponent s hs v i).re : ℂ) +
      Complex.I * ((centralInvariantComponent s hs v i).im : ℂ) =
        centralInvariantComponent s hs v i
    simpa only [mul_comm] using (Complex.re_add_im (centralInvariantComponent s hs v i))
  · change -((centralInvariantComponent s hs v i).re : ℂ) +
      Complex.I * -((centralInvariantComponent s hs v i).im : ℂ) =
        -centralInvariantComponent s hs v i
    have he := congrArg Neg.neg
      (Complex.re_add_im (centralInvariantComponent s hs v i))
    simpa only [neg_add_rev, neg_mul, mul_neg, add_comm, mul_comm] using he

private def centralAntiReal (v : Fin n → ℂ) : Fin n → ℝ :=
  fun i ↦ (centralAntiComponent s hs v i).re

private def centralAntiImag (v : Fin n → ℂ) : Fin n → ℝ :=
  fun i ↦ (centralAntiComponent s hs v i).im

private theorem centralAntiReal_paired (v : Fin n → ℂ) (i : Fin n) :
    centralAntiReal s hs v (centralPairedAxes s hs i) =
      -centralAntiReal s hs v i := by
  exact congrArg Complex.re (centralAntiComponent_paired s hs v i)

private theorem centralAntiImag_paired (v : Fin n → ℂ) (i : Fin n) :
    centralAntiImag s hs v (centralPairedAxes s hs i) =
      -centralAntiImag s hs v i := by
  exact congrArg Complex.im (centralAntiComponent_paired s hs v i)

/-- The element with the anti-invariant part of a complex diagonal weight. -/
def centralAntiLift (v : Fin n → ℂ) :
    ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ :=
  originalNativeParameterElement n (centralAntiReal s hs v) +
    Complex.I • originalNativeParameterElement n (centralAntiImag s hs v)

theorem centralAntiLift_mem_commonCartan (v : Fin n → ℂ) :
    centralAntiLift s hs v ∈ centralCommonCartan s hs := by
  change _ + Complex.I • _ ∈ centralCommonCartan s hs
  apply add_mem
  · exact centralParameter_mem_commonCartan s hs _
      (centralAntiReal_paired s hs v)
  · exact (centralCommonCartan s hs).smul_mem _
      (centralParameter_mem_commonCartan s hs _
        (centralAntiImag_paired s hs v))

theorem centralAntiLift_theta_fixed (v : Fin n → ℂ) :
    complexificationLieEquiv (symplecticNegativeTranspose (ι := Fin n))
      (centralAntiLift s hs v) = centralAntiLift s hs v := by
  unfold centralAntiLift
  rw [map_add, map_smul, centralParameter_theta (n := n),
    centralParameter_theta (n := n)]

private theorem centralAntiLift_coordinates (v : Fin n → ℂ) :
    (centralCommonCoordinates s hs (centralAntiLift s hs v)).val =
      Matrix.diagonal (nativeSignedDiagonal (centralAntiComponent s hs v)) := by
  unfold centralAntiLift
  rw [map_add, map_smul]
  change (centralCommonCoordinates s hs
      (originalNativeParameterElement n (centralAntiReal s hs v))).val +
    Complex.I • (centralCommonCoordinates s hs
      (originalNativeParameterElement n (centralAntiImag s hs v))).val = _
  rw [centralCommonCoordinates_parameter s hs _ (centralAntiReal_paired s hs v),
    centralCommonCoordinates_parameter s hs _ (centralAntiImag_paired s hs v)]
  simp only [Matrix.diagonal_neg, Matrix.fromBlocks_diagonal]
  rw [← Matrix.diagonal_smul, Matrix.diagonal_add]
  congr 1
  funext k
  rcases k with i | i
  · change ((centralAntiComponent s hs v i).re : ℂ) +
      Complex.I * ((centralAntiComponent s hs v i).im : ℂ) =
        centralAntiComponent s hs v i
    simpa only [mul_comm] using (Complex.re_add_im (centralAntiComponent s hs v i))
  · change -((centralAntiComponent s hs v i).re : ℂ) +
      Complex.I * -((centralAntiComponent s hs v i).im : ℂ) =
        -centralAntiComponent s hs v i
    have he := congrArg Neg.neg (Complex.re_add_im (centralAntiComponent s hs v i))
    simpa only [neg_add_rev, neg_mul, mul_neg, add_comm, mul_comm] using he

private theorem diagonal_symplectic_recover
    (Y : LieAlgebra.Symplectic.sp (Fin n) ℂ) (hY : Y.val.IsDiag) :
    Y.val = Matrix.diagonal
      (nativeSignedDiagonal Y.val.toBlocks₁₁.diag) := by
  have hu : Y.val.toBlocks₁₂ = 0 := by
    ext i j
    exact hY (by simp)
  have hl : Y.val.toBlocks₂₁ = 0 := by
    ext i j
    exact hY (by simp)
  have ha : Y.val.toBlocks₁₁.IsDiag := fun i j hij ↦ hY (by simpa using hij)
  have he : Y = symplecticLevi (Matrix.diagonal Y.val.toBlocks₁₁.diag) :=
    (symplectic_compact_eq_Levi (I := Fin n) Y ⟨hu, hl⟩).trans
      (congrArg symplecticLevi (Matrix.IsDiag.diagonal_diag ha).symm)
  exact (congrArg Subtype.val he).trans (symplecticLevi_diagonal_matrix _)

/-- Every element of the actual common Cartan is the sum of its split
and compact lifts, with both summands determined by its diagonal
coordinates. -/
theorem centralCommonCartan_decomposition (H : centralCommonCartan s hs) :
    let v : Fin n → ℂ :=
      ((centralCommonCoordinates s hs H.val).val.toBlocks₁₁.diag)
    H.val = centralInvariantLift s hs v + centralAntiLift s hs v := by
  dsimp only
  let C := centralCommonCoordinates s hs
  let v : Fin n → ℂ := (C H.val).val.toBlocks₁₁.diag
  apply C.injective
  apply Subtype.ext
  change (C H.val).val = (C (centralInvariantLift s hs v + centralAntiLift s hs v)).val
  rw [diagonal_symplectic_recover (C H.val) H.property, map_add]
  change Matrix.diagonal (nativeSignedDiagonal v) =
    (C (centralInvariantLift s hs v)).val + (C (centralAntiLift s hs v)).val
  rw [centralInvariantLift_coordinates, centralAntiLift_coordinates, Matrix.diagonal_add]
  congr 1
  funext k
  rcases k with i | i
  · exact (centralComponents_add s hs v i).symm
  · change -v i = -centralInvariantComponent s hs v i -
        centralAntiComponent s hs v i
    simp only [sub_eq_add_neg, ← neg_add]
    exact congrArg Neg.neg (centralComponents_add s hs v i).symm

/-- The negative eigenspace of the original Cartan involution inside
the common Cartan is exactly the complex span of the constructed real
split directions. -/
theorem centralCommonCartan_theta_neg_mem_splitSpan
    (H : centralCommonCartan s hs)
    (hH : complexificationLieEquiv (symplecticNegativeTranspose (ι := Fin n)) H.val =
      -H.val) : H.val ∈ centralComplexSplitSpan s hs := by
  let v : Fin n → ℂ := (centralCommonCoordinates s hs H.val).val.toBlocks₁₁.diag
  let A := centralInvariantLift s hs v
  let B := centralAntiLift s hs v
  have hA : A ∈ centralComplexSplitSpan s hs := centralInvariantLift_mem_splitSpan s hs v
  have hθA : complexificationLieEquiv (symplecticNegativeTranspose (ι := Fin n)) A =
      -A := centralComplexSplitSpan_theta_neg s hs ⟨A, hA⟩
  have hθB : complexificationLieEquiv (symplecticNegativeTranspose (ι := Fin n)) B =
      B := centralAntiLift_theta_fixed s hs v
  have hdecomp : H.val = A + B := centralCommonCartan_decomposition s hs H
  rw [hdecomp, map_add, hθA, hθB] at hH
  have hBeq : B = -B := by
    have he : -A + B = -A + -B := by simpa only [neg_add] using hH
    exact add_left_cancel he
  have hB : B = 0 := by
    have htwo : (2 : ℂ) • B = 0 := by
      rw [two_smul]
      calc
        B + B = -B + B := congrArg (· + B) hBeq
        _ = 0 := neg_add_cancel _
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  rw [hdecomp, hB, add_zero]
  exact hA

/-- The intrinsic negative Cartan space and the explicitly constructed
complex split space coincide. -/
theorem centralCommonCartan_theta_neg_iff_splitSpan
    (H : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :
    (H ∈ centralCommonCartan s hs ∧
      complexificationLieEquiv (symplecticNegativeTranspose (ι := Fin n)) H = -H) ↔
        H ∈ centralComplexSplitSpan s hs := by
  constructor
  · rintro ⟨hC, hθ⟩
    exact centralCommonCartan_theta_neg_mem_splitSpan s hs ⟨H, hC⟩ hθ
  · intro hS
    exact ⟨centralComplexSplitSpan_le_commonCartan s hs hS,
      centralComplexSplitSpan_theta_neg s hs ⟨H, hS⟩⟩

/-- The negative part of the actual common Cartan centralizes every
element of the ordinary Levi. This is the split-centrality condition
in the SR–V Cartan geometry for the central symplectic datum. -/
theorem centralCommonCartan_split_central {j b : ℕ} (mu : Fin n → ℤ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (X : OrdinaryInduction.SRV.elementCentralizer (centralRegularComplexSplit s hs))
    (H : centralCommonCartan s hs)
    (hθ : centralCommonCartan_theta s hs mu hlen hform H = -H) :
    ⁅H.val, X.val⁆ = 0 := by
  have hθ' : complexificationLieEquiv (symplecticNegativeTranspose (ι := Fin n)) H.val =
      -H.val := by
    have he := congrArg Subtype.val hθ
    change (complexificationLieEquiv (symplecticNegativeTranspose (ι := Fin n))) H.val =
      -H.val at he
    exact he
  exact centralComplexSplitSpan_central_in_ordinaryLevi s hs
    ⟨H.val, centralCommonCartan_theta_neg_mem_splitSpan s hs H hθ'⟩ X

end ClassicalFPP.SectionFour
