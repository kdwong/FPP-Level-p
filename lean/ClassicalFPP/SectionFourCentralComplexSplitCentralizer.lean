import ClassicalFPP.RealSplitCentralizer
import ClassicalFPP.SectionFourCentralThetaCartan

/-! A regular real split element has the same complex centralizer as
the full real split subalgebra. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

private def complexSplitWeights (d : centralSplitFunctions s hs) : Fin n ⊕ Fin n → ℂ :=
  Sum.elim (fun i ↦ (d.val i : ℂ)) (fun i ↦ -(d.val i : ℂ))

private def complexRegularSplitWeights : Fin n ⊕ Fin n → ℂ :=
  complexSplitWeights s hs (centralRegularSplitFunction s hs)

private theorem complexRegularSplitWeights_equal (d : centralSplitFunctions s hs)
    (i j : Fin n ⊕ Fin n)
    (h : complexRegularSplitWeights s hs i = complexRegularSplitWeights s hs j) :
    complexSplitWeights s hs d i = complexSplitWeights s hs d j := by
  have hc (k : Fin n ⊕ Fin n) :
      complexRegularSplitWeights s hs k = (centralRegularSplitWeights s hs k : ℂ) := by
    rcases k with k | k <;>
      simp [complexRegularSplitWeights, complexSplitWeights,
        centralRegularSplitWeights, centralRegularSplitFunction]
  rw [hc i, hc j] at h
  have hr : centralRegularSplitWeights s hs i = centralRegularSplitWeights s hs j := by
    apply Complex.ofReal_injective
    exact h
  have he := centralRegularSplitWeights_equal s hs d i j hr
  have hd (k : Fin n ⊕ Fin n) :
      complexSplitWeights s hs d k =
        ((Sum.elim d.val (fun t ↦ -d.val t) k : ℝ) : ℂ) := by
    rcases k with k | k <;> simp [complexSplitWeights]
  rw [hd i, hd j]
  exact congrArg (fun x : ℝ ↦ (x : ℂ)) he

/-- The centralizer of one positive regular split element equals the
centralizer of every split direction after extension of scalars to ℂ. -/
theorem central_complex_split_centralizer_regular
    (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    X * Matrix.diagonal (complexRegularSplitWeights s hs) =
        Matrix.diagonal (complexRegularSplitWeights s hs) * X ↔
      ∀ d : centralSplitFunctions s hs,
        X * Matrix.diagonal (complexSplitWeights s hs d) =
          Matrix.diagonal (complexSplitWeights s hs d) * X := by
  constructor
  · intro h d
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have he := congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ↦ M i j) h
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    by_cases hij : complexRegularSplitWeights s hs i = complexRegularSplitWeights s hs j
    · rw [complexRegularSplitWeights_equal s hs d i j hij]
      exact mul_comm _ _
    · have hz : (complexRegularSplitWeights s hs i -
          complexRegularSplitWeights s hs j) * X i j = 0 := by
        calc
          _ = complexRegularSplitWeights s hs i * X i j -
              X i j * complexRegularSplitWeights s hs j := by ring
          _ = 0 := sub_eq_zero.mpr he.symm
      have hx : X i j = 0 :=
        (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hij)
      simp only [hx, zero_mul, mul_zero]
  · intro h
    exact h (centralRegularSplitFunction s hs)

private theorem centralCommonCoordinates_split (d : centralSplitFunctions s hs) :
    (centralCommonCoordinates s hs
      ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d)).val =
        Matrix.diagonal (complexSplitWeights s hs d) := by
  rw [centralCommonCoordinates_realSplit]
  simp only [Matrix.diagonal_neg, Matrix.fromBlocks_diagonal]
  rfl

/-- In the actual complexified real symplectic Lie algebra, an element
centralizes the chosen regular split element if and only if it
centralizes every element of the constructed real split subalgebra. -/
theorem central_complexLie_split_centralizer_regular
    (X : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :
    ⁅centralRegularComplexSplit s hs, X⁆ = 0 ↔
      ∀ d : centralSplitFunctions s hs,
        ⁅(1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d, X⁆ = 0 := by
  let C := centralCommonCoordinates s hs
  have hcommute (H : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)
      (v : Fin n ⊕ Fin n → ℂ) (hH : (C H).val = Matrix.diagonal v) :
      ⁅H, X⁆ = 0 ↔
        (C X).val * Matrix.diagonal v = Matrix.diagonal v * (C X).val := by
    constructor
    · intro h
      have he := congrArg
        (fun Y : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ ↦ (C Y).val) h
      change (C ⁅H, X⁆).val = (C (0 : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)).val at he
      rw [C.map_lie, map_zero] at he
      change (C H).val * (C X).val - (C X).val * (C H).val = 0 at he
      rw [hH] at he
      exact (sub_eq_zero.mp he).symm
    · intro h
      apply C.injective
      apply Subtype.ext
      change (C ⁅H, X⁆).val = (C (0 : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)).val
      rw [C.map_lie, map_zero]
      change (C H).val * (C X).val - (C X).val * (C H).val = 0
      rw [hH]
      exact sub_eq_zero.mpr h.symm
  have hr : (C (centralRegularComplexSplit s hs)).val =
      Matrix.diagonal (complexRegularSplitWeights s hs) := by
    exact centralCommonCoordinates_split s hs (centralRegularSplitFunction s hs)
  constructor
  · intro h d
    apply (hcommute _ _ (centralCommonCoordinates_split s hs d)).mpr
    exact (central_complex_split_centralizer_regular s hs (C X).val).mp
      ((hcommute _ _ hr).mp h) d
  · intro h
    exact h (centralRegularSplitFunction s hs)

/-- Every constructed split direction belongs to the centre of the
ordinary Levi defined by the chosen regular split element. -/
theorem centralRealSplit_central_in_ordinaryLevi
    (d : centralSplitFunctions s hs)
    (X : OrdinaryInduction.SRV.elementCentralizer (centralRegularComplexSplit s hs)) :
    ⁅(1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d, X.val⁆ = 0 :=
  (central_complexLie_split_centralizer_regular s hs X.val).mp X.property d

/-- The complex span of the actual real split directions. -/
def centralComplexSplitSpan :
    Submodule ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Submodule.span ℂ (Set.range fun d : centralSplitFunctions s hs ↦
    (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d)

/-- The full complex split subspace is central in the ordinary Levi. -/
theorem centralComplexSplitSpan_central_in_ordinaryLevi
    (H : centralComplexSplitSpan s hs)
    (X : OrdinaryInduction.SRV.elementCentralizer (centralRegularComplexSplit s hs)) :
    ⁅H.val, X.val⁆ = 0 := by
  refine Submodule.span_induction (p := fun Y _ ↦ ⁅Y, X.val⁆ = 0)
    ?_ ?_ ?_ ?_ H.property
  · rintro _ ⟨d, rfl⟩
    exact centralRealSplit_central_in_ordinaryLevi s hs d X
  · exact zero_lie _
  · intro Y Z _ _ hY hZ
    rw [add_lie, hY, hZ, zero_add]
  · intro a Y _ hY
    rw [smul_lie, hY, smul_zero]

/-- Every complex split direction belongs to the constructed common Cartan. -/
theorem centralComplexSplitSpan_le_commonCartan :
    centralComplexSplitSpan s hs ≤ (centralCommonCartan s hs).toSubmodule := by
  apply Submodule.span_le.mpr
  rintro _ ⟨d, rfl⟩
  exact centralRealSplit_mem_commonCartan s hs d

/-- The complex span of the real split directions lies in the negative
eigenspace of the original Cartan involution. -/
theorem centralComplexSplitSpan_theta_neg (H : centralComplexSplitSpan s hs) :
    complexificationLieEquiv (symplecticNegativeTranspose (ι := Fin n)) H.val =
      -H.val := by
  let θ := complexificationLieEquiv (symplecticNegativeTranspose (ι := Fin n))
  refine Submodule.span_induction (p := fun Y _ ↦ θ Y = -Y) ?_ ?_ ?_ ?_ H.property
  · rintro _ ⟨d, rfl⟩
    exact centralRealSplit_theta s hs d
  · simp
  · intro Y Z _ _ hY hZ
    simp only [map_add, hY, hZ, neg_add]
  · intro a Y _ hY
    simp only [map_smul, hY, smul_neg]

end ClassicalFPP.SectionFour
