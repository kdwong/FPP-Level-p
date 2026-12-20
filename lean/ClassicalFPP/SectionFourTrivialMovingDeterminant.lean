import ClassicalFPP.SectionFourTrivialCentrality
import ClassicalFPP.SectionFourLemma47CompactProduct
import ClassicalFPP.RealMatrixLogDet
import ClassicalFPP.ParabolicParameterCharacters

/-! The determinant character of the real moving flag parabolic. -/

noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (E : Finset (Fin n))

local notation "P" => symplecticSplitFlagParabolic (trivialLineMovingGrading E)
local notation "D" => Fin n ⊕ Fin n

private def movingPositiveAxis : E ↪ D :=
  ⟨fun i ↦ .inl i.val, fun _ _ h ↦ Subtype.ext (Sum.inl.inj h)⟩

private def originalMovingPositiveRestriction : Matrix D D ℝ →ₗ[ℝ] Matrix E E ℝ where
  toFun X := X.submatrix (movingPositiveAxis E) (movingPositiveAxis E)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem originalMovingPositiveRestriction_one :
    originalMovingPositiveRestriction E 1 = 1 :=
  Matrix.submatrix_one _ (movingPositiveAxis E).injective

private def originalMovingPositiveBlockMatrix : P →* Matrix E E ℝ where
  toFun g := originalMovingPositiveRestriction E g.val.val
  map_one' := originalMovingPositiveRestriction_one E
  map_mul' g h := by
    classical
    ext i j
    let axis : Fin n ↪ D := ⟨Sum.inl, Sum.inl_injective⟩
    let f (k : D) := g.val.val (.inl i.val) k * h.val.val k (.inl j.val)
    change ∑ k, f k = ∑ k : E, f (.inl k.val)
    have heq : ∑ k ∈ E.map axis, f k = ∑ k, f k := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have htri := h.property
      change h.val.val.BlockTriangular (fun k ↦
        -OrdinaryInduction.splitDiagonalWeights (R := ℝ) (trivialLineMovingGrading E) k) at htri
      have hj : trivialLineMovingGrading E j.val = 1 := if_pos j.property
      have hz : h.val.val k (.inl j.val) = 0 := by
        apply htri
        rcases k with k | k
        · have hk' : k ∉ E := fun hm ↦ hk (Finset.mem_map_of_mem axis hm)
          change -trivialLineMovingGrading E j.val < -trivialLineMovingGrading E k
          norm_num [hj, trivialLineMovingGrading, hk']
        · change -trivialLineMovingGrading E j.val < -(-trivialLineMovingGrading E k)
          rw [hj, neg_neg]
          unfold trivialLineMovingGrading
          split <;> norm_num
      exact mul_eq_zero_of_right _ hz
    rw [← heq, Finset.sum_map, Finset.sum_coe_sort E (fun k ↦ f (.inl k))]
    rfl

/-- The logarithm of the absolute determinant on the positive moving
eigenspace is a character of the actual real symplectic flag parabolic. -/
def originalMovingLogAbsDet : P →* Multiplicative ℝ :=
  (MatrixNormalization.logAbsDet (n := E)).comp (originalMovingPositiveBlockMatrix E).toHomUnits

/-- The moving determinant is trivial on the compact intersection of
the moving parabolic. -/
theorem originalMovingLogAbsDet_eq_zero_of_orthogonal (g : P)
    (hg : g.val.valᵀ * g.val.val = 1) : (originalMovingLogAbsDet E g).toAdd = 0 := by
  let B := (originalMovingPositiveBlockMatrix E).toHomUnits
  have hr : g.val.val * (g⁻¹).val.val = 1 := congrArg (fun a : P ↦ a.val.val) (mul_inv_cancel g)
  have hginv : (g⁻¹).val.val = g.val.valᵀ := by
    calc
      (g⁻¹).val.val = (g.val.valᵀ * g.val.val) * (g⁻¹).val.val := by rw [hg, one_mul]
      _ = g.val.valᵀ := by rw [mul_assoc, hr, mul_one]
  have ht : (B g).valᵀ = (B (g⁻¹)).val := by
    change (originalMovingPositiveRestriction E g.val.val)ᵀ =
      originalMovingPositiveRestriction E (g⁻¹).val.val
    rw [hginv]
    rfl
  apply MatrixNormalization.logAbsDet_eq_zero_of_orthogonal (B g)
  rw [ht, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]

/-- The moving determinant is trivial on the unipotent radical of a
split flag contained in the moving parabolic. The two hypotheses express
flag preservation and the identity action on the successive quotients. -/
theorem originalMovingLogAbsDet_eq_zero_of_fine_unipotent (g : P) (w : Fin n → ℝ)
    (htri : g.val.val.BlockTriangular (fun i ↦
      -OrdinaryInduction.splitDiagonalWeights (R := ℝ) w i))
    (hgrade : ∀ i j : Fin n, w i = w j →
      g.val.val (.inl i) (.inl j) = if i = j then 1 else 0) :
    (originalMovingLogAbsDet E g).toAdd = 0 := by
  classical
  let M := originalMovingPositiveRestriction E g.val.val
  let b : E → ℝ := fun i ↦ -w i.val
  have hM : M.BlockTriangular b := htri.submatrix (f := movingPositiveAxis E)
  have hdet : M.det = 1 := by
    rw [hM.det]
    apply Finset.prod_eq_one
    intro c _
    have hb : M.toSquareBlock b c = 1 := by
      ext i j
      have he : w i.val.val = w j.val.val := neg_injective (i.property.trans j.property.symm)
      rw [Matrix.one_apply]
      change g.val.val (.inl i.val.val) (.inl j.val.val) = _
      rw [hgrade _ _ he]
      have hEq : i.val.val = j.val.val ↔ i = j := ⟨fun h ↦ Subtype.ext (Subtype.ext h),
        fun h ↦ congrArg (fun k ↦ k.val.val) h⟩
      rw [if_congr hEq rfl rfl]
    rw [hb, Matrix.det_one]
  change Real.log M.det = 0
  rw [hdet, Real.log_one]

/-- The scalar character of exponent `v` on the positive moving block. -/
def originalMovingDeterminantTwist (v : ℂ) : P →* ℂˣ :=
  NormalizedParabolic.parameterCharacter (originalMovingLogAbsDet E)
    (v • Complex.ofRealCLM.toLinearMap)

/-- The moving twist fixes the compact inducing coefficient. -/
theorem originalMovingDeterminantTwist_eq_one_of_orthogonal (v : ℂ) (g : P)
    (hg : g.val.valᵀ * g.val.val = 1) : originalMovingDeterminantTwist E v g = 1 := by
  apply Units.ext
  rw [originalMovingDeterminantTwist, NormalizedParabolic.parameterCharacter_apply,
    originalMovingLogAbsDet_eq_zero_of_orthogonal E g hg, map_zero, Complex.exp_zero]
  rfl

/-- The moving twist is trivial on the unipotent matrices in the finer
flag. This is the scalar cancellation in the integral on the larger Levi. -/
theorem originalMovingDeterminantTwist_eq_one_of_fine_unipotent (v : ℂ) (g : P)
    (w : Fin n → ℝ) (htri : g.val.val.BlockTriangular (fun i ↦
      -OrdinaryInduction.splitDiagonalWeights (R := ℝ) w i))
    (hgrade : ∀ i j : Fin n, w i = w j →
      g.val.val (.inl i) (.inl j) = if i = j then 1 else 0) :
    originalMovingDeterminantTwist E v g = 1 := by
  apply Units.ext
  rw [originalMovingDeterminantTwist, NormalizedParabolic.parameterCharacter_apply,
    originalMovingLogAbsDet_eq_zero_of_fine_unipotent E g w htri hgrade, map_zero, Complex.exp_zero]
  rfl

/-- The matrix differential at the identity of that logarithm is the
sum of the diagonal entries on the positive moving lines. -/
theorem originalMovingLogAbsDet_hasFDerivAt :
    HasFDerivAt
      (fun X : Matrix D D ℝ ↦ Real.log (originalMovingPositiveRestriction E X).det)
      (∑ i ∈ E, Matrix.entryLinearMap ℝ ℝ (Sum.inl i) (Sum.inl i)).toContinuousLinearMap
      (1 : Matrix D D ℝ) := by
  classical
  have h := MatrixNormalization.hasFDerivAt_log_det_one (n := E)
  rw [← originalMovingPositiveRestriction_one E] at h
  have hc := h.comp 1 (originalMovingPositiveRestriction E).toContinuousLinearMap.hasFDerivAt
  have hderiv : (Matrix.traceLinearMap E ℝ ℝ).toContinuousLinearMap.comp
      (originalMovingPositiveRestriction E).toContinuousLinearMap =
      (∑ i ∈ E, Matrix.entryLinearMap ℝ ℝ (Sum.inl i) (Sum.inl i)).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro X
    change (∑ i : E, X (.inl i.val) (.inl i.val)) =
      (∑ i ∈ E, Matrix.entryLinearMap ℝ ℝ (Sum.inl i) (Sum.inl i)) X
    rw [LinearMap.sum_apply]
    exact Finset.sum_coe_sort E (fun i : Fin n ↦ X (.inl i) (.inl i))
  rw [← hderiv]
  exact hc

/-- Along a differentiable curve through the identity, the differential
of the moving twist is `v` times the positive moving trace. -/
theorem originalMovingDeterminantTwist_hasDerivAt (v : ℂ) (g : ℝ → P)
    (hg : g 0 = 1) (X : Matrix D D ℝ) (hX : HasDerivAt (fun t ↦ (g t).val.val) X 0) :
    HasDerivAt (fun t ↦ (originalMovingDeterminantTwist E v (g t) : ℂ))
      (v * ↑(∑ i ∈ E, X (.inl i) (.inl i))) 0 := by
  let l : ℝ → ℝ := fun t ↦ (originalMovingLogAbsDet E (g t)).toAdd
  have hl₀ : l 0 = 0 := by
    change (originalMovingLogAbsDet E (g 0)).toAdd = 0
    rw [hg, map_one]
    rfl
  have hm : (g 0).val.val = 1 := congrArg (fun a : P ↦ a.val.val) hg
  have hd := originalMovingLogAbsDet_hasFDerivAt E
  rw [← hm] at hd
  have hl : HasDerivAt l (∑ i ∈ E, X (.inl i) (.inl i)) 0 := by
    have hcomp := hd.comp_hasDerivAt 0 hX
    change HasDerivAt l
      ((∑ i ∈ E, Matrix.entryLinearMap ℝ ℝ (Sum.inl i) (Sum.inl i)) X) 0 at hcomp
    rwa [LinearMap.sum_apply] at hcomp
  have h := (hl.ofReal_comp.const_mul v).cexp
  change HasDerivAt (fun t ↦ Complex.exp (v * (l t : ℂ))) _ 0 at h
  rw [hl₀, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h
  exact h

end ClassicalFPP.SectionFour
