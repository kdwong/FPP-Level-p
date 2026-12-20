import ClassicalFPP.SectionFourMovingBlockParabolicGroup
import ClassicalFPP.RealMatrixLogDet

/-! The logarithmic determinant of the positive moving block. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups
open scoped Matrix.Norms.Operator

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {r s : ℕ} (hs : 2 * s ≤ r)

local notation "Line" => centralOrdinaryLineIndices (n := r) s
local notation "C" => centralRealCartanChange s hs
local notation "P" E => centralMovingLineParabolicGroup hs E
local notation "w" E => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
  (centralMovingLineSplitFunctions hs E).val

/-- Indices of the positive eigenspace of the moving grading. -/
def MovingPositiveIndex (E : Finset Line) :=
  {i : Fin r ⊕ Fin r // 1 ≤ (w E) i}

instance (E : Finset Line) : Fintype (MovingPositiveIndex hs E) :=
  inferInstanceAs (Fintype {i : Fin r ⊕ Fin r // 1 ≤ (w E) i})

instance (E : Finset Line) : DecidableEq (MovingPositiveIndex hs E) :=
  inferInstanceAs (DecidableEq {i : Fin r ⊕ Fin r // 1 ≤ (w E) i})

local notation "I₊" E => MovingPositiveIndex hs E
local notation "e" => MulAut.conj ((C)⁻¹)

private theorem movingFrame_matrix (a : Matrix.symplecticGroup (Fin r) ℝ) :
    (e a).val = ((C)⁻¹).val * a.val * (C).val := by
  change ((C)⁻¹).val * a.val * (((C)⁻¹)⁻¹).val = _
  rw [inv_inv]

/-- Restriction to the positive moving eigenspace in the mixed symplectic frame.
The flag condition makes this a multiplicative map on the moving parabolic. -/
private def movingPositiveMatrix (E : Finset Line) : (P E) →* Matrix (I₊ E) (I₊ E) ℝ where
  toFun g := (((C)⁻¹).val * g.val.val * (C).val).submatrix Subtype.val Subtype.val
  map_one' := by
    have h : ((C)⁻¹).val * (C).val = 1 := congrArg Subtype.val (inv_mul_cancel (C))
    change (((C)⁻¹).val * 1 * (C).val).submatrix Subtype.val Subtype.val = 1
    rw [mul_one, h]
    exact Matrix.submatrix_one Subtype.val Subtype.val_injective
  map_mul' g h := by
    change (((C)⁻¹).val * (g.val * h.val).val * (C).val).submatrix Subtype.val Subtype.val =
      (((C)⁻¹).val * g.val.val * (C).val).submatrix Subtype.val Subtype.val *
      (((C)⁻¹).val * h.val.val * (C).val).submatrix Subtype.val Subtype.val
    simp only [← movingFrame_matrix hs, map_mul]
    change (((e g.val).val) * ((e h.val).val)).submatrix Subtype.val Subtype.val =
      (e g.val).val.submatrix Subtype.val Subtype.val *
        (e h.val).val.submatrix Subtype.val Subtype.val
    ext i j
    let f : Fin r ⊕ Fin r → ℝ := fun k ↦ (e g.val).val i.val k * (e h.val).val k j.val
    let S : Finset (Fin r ⊕ Fin r) := Finset.univ.filter (fun k ↦ 1 ≤ (w E) k)
    have hS (k : Fin r ⊕ Fin r) : k ∈ S ↔ 1 ≤ (w E) k := by simp [S]
    change (∑ k, f k) = ∑ k : I₊ E, f k.val
    have hf : ∑ k ∈ S, f k = ∑ k, f k := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have hk' : ¬ 1 ≤ (w E) k := fun hₖ ↦ hk ((hS k).mpr hₖ)
      have ht : (e h.val).val.BlockTriangular (fun k ↦ -(w E) k) := by
        rw [movingFrame_matrix hs]
        exact (centralRealSplitFlagParabolic_mem hs _ h.val).mp h.property
      change (e g.val).val i.val k * (e h.val).val k j.val = 0
      rw [ht (show -(w E) j.val < -(w E) k from
        neg_lt_neg ((lt_of_not_ge hk').trans_le j.property)), mul_zero]
    exact hf.symm.trans (Finset.sum_subtype S hS f)

/-- The action of the moving flag parabolic on the positive moving eigenspace. -/
def centralMovingPositiveBlock (E : Finset Line) : (P E) →* GL (I₊ E) ℝ :=
  (movingPositiveMatrix hs E).toHomUnits

/-- The logarithm of the absolute determinant of the moving block. -/
def centralMovingLogAbsDet (E : Finset Line) : (P E) →* Multiplicative ℝ :=
  (MatrixNormalization.logAbsDet (n := I₊ E)).comp (centralMovingPositiveBlock hs E)

theorem centralMovingLogAbsDet_apply (E : Finset Line) (g : P E) :
    (centralMovingLogAbsDet hs E g).toAdd =
      Real.log ((((C)⁻¹).val * g.val.val * (C).val).submatrix
        (Subtype.val : (I₊ E) → Fin r ⊕ Fin r) Subtype.val).det := rfl

/-- The moving determinant is trivial on the orthogonal points of the
moving parabolic, hence on its intersection with the real maximal compact group. -/
theorem centralMovingLogAbsDet_eq_zero_of_orthogonal (E : Finset Line) (g : P E)
    (hg : g.val.valᵀ * g.val.val = 1) :
    (centralMovingLogAbsDet hs E g).toAdd = 0 := by
  have hinv (a : Matrix.symplecticGroup (Fin r) ℝ) (ha : a.valᵀ * a.val = 1) :
      (a⁻¹).val = a.valᵀ := by
    have hr : a.val * (a⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel a)
    calc
      (a⁻¹).val = (a.valᵀ * a.val) * (a⁻¹).val := by rw [ha, one_mul]
      _ = a.valᵀ := by rw [mul_assoc, hr, mul_one]
  have hC := centralRealCartanChange_orthogonal s hs
  have horth : (e g.val).valᵀ * (e g.val).val = 1 := by
    rw [movingFrame_matrix hs, hinv (C) hC, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [mul_assoc]
    rw [← mul_assoc (C).val (C).valᵀ, mul_eq_one_comm.mp hC, one_mul,
      ← mul_assoc g.val.valᵀ g.val.val, hg, one_mul, hC]
  have ht : (e (g⁻¹).val).val = (e g.val).valᵀ := by
    change (e (g.val⁻¹)).val = _
    rw [map_inv, hinv _ horth]
  let B := centralMovingPositiveBlock hs E
  have hB (a : P E) : (B a).val =
      (e a.val).val.submatrix Subtype.val Subtype.val := by
    change (((C)⁻¹).val * a.val.val * (C).val).submatrix Subtype.val Subtype.val = _
    rw [movingFrame_matrix hs]
  have hBt : (B (g⁻¹)).val = (B g).valᵀ := by
    rw [hB, hB, ht]
    rfl
  apply MatrixNormalization.logAbsDet_eq_zero_of_orthogonal (B g)
  rw [← hBt, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]

/-- Restriction of an infinitesimal matrix to the positive moving block. -/
def centralMovingPositiveRestriction (E : Finset Line) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ →ₗ[ℝ] Matrix (I₊ E) (I₊ E) ℝ where
  toFun X := X.submatrix Subtype.val Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem movingPositiveRestriction_one (E : Finset Line) :
    centralMovingPositiveRestriction hs E 1 = 1 :=
  Matrix.submatrix_one Subtype.val Subtype.val_injective

/-- The trace on the positive block is the sum over the original moving lines. -/
theorem centralMovingPositiveRestriction_trace (E : Finset Line)
    (X : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ) :
    Matrix.trace (centralMovingPositiveRestriction hs E X) =
      ∑ q ∈ E, X (.inl (signOrdinaryLineAxis s hs q)) (.inl (signOrdinaryLineAxis s hs q)) := by
  let a : Line ↪ Fin r ⊕ Fin r :=
    ⟨fun q ↦ .inl (signOrdinaryLineAxis s hs q),
      fun _ _ h ↦ (signOrdinaryLineAxis s hs).injective (Sum.inl.inj h)⟩
  let S := E.map a
  have hS (k : Fin r ⊕ Fin r) : k ∈ S ↔ 1 ≤ (w E) k := by
    have hd (i : Fin r) : (centralMovingLineSplitFunctions hs E).val i =
        if centralSplitAxis s hs i ∈ E.map ⟨Subtype.val, Subtype.val_injective⟩
          then 1 else 0 := rfl
    cases k with
    | inl i =>
      change Sum.inl i ∈ S ↔ 1 ≤ (centralMovingLineSplitFunctions hs E).val i
      rw [hd]
      have he : Sum.inl i ∈ S ↔
          centralSplitAxis s hs i ∈ E.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        simp only [S, Finset.mem_map]
        constructor
        · rintro ⟨q, hq, h⟩
          have hi : signOrdinaryLineAxis s hs q = i := Sum.inl.inj h
          exact ⟨q, hq, ((centralSplitAxis_eq_iff s hs q.val i).mpr (Or.inl hi.symm)).symm⟩
        · rintro ⟨q, hq, h⟩
          rcases (centralSplitAxis_eq_iff s hs q.val i).mp h.symm with he | ⟨hlt, _⟩
          · exact ⟨q, hq, congrArg Sum.inl he.symm⟩
          · exact (not_lt_of_ge q.property hlt).elim
      rw [he]
      split_ifs <;> simp_all
    | inr i =>
      change Sum.inr i ∈ S ↔ 1 ≤ -(centralMovingLineSplitFunctions hs E).val i
      rw [hd]
      have hni : Sum.inr i ∉ S := by simp [S, Finset.mem_map, a]
      rw [iff_false_left hni]
      split_ifs <;> norm_num
  change (∑ k : I₊ E, X k.val k.val) = _
  exact (Finset.sum_subtype S hS (fun k ↦ X k k)).symm.trans (Finset.sum_map E a _)

/-- The differential at the identity of the positive moving block's logarithmic
determinant, in mixed matrix coordinates, is the trace on that block. -/
theorem centralMovingLogAbsDet_hasFDerivAt (E : Finset Line) :
    HasFDerivAt
      (fun X : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ ↦
        Real.log (centralMovingPositiveRestriction hs E X).det)
      (((Matrix.traceLinearMap (I₊ E) ℝ ℝ).comp
        (centralMovingPositiveRestriction hs E)).toContinuousLinearMap) 1 := by
  have h := (MatrixNormalization.hasFDerivAt_log_det_one (n := I₊ E))
  rw [← movingPositiveRestriction_one hs E] at h
  exact h.comp 1 (centralMovingPositiveRestriction hs E).toContinuousLinearMap.hasFDerivAt

/-- For a differentiable matrix curve in the moving flag, the derivative
of the logarithmic determinant is the trace of its positive moving block. -/
theorem centralMovingLogAbsDet_hasDerivAt_curve (E : Finset Line) (g : ℝ → P E)
    (X : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ) (hg : g 0 = 1)
    (hX : HasDerivAt (fun t ↦ ((C)⁻¹).val * (g t).val.val * (C).val) X 0) :
    HasDerivAt (fun t ↦ (centralMovingLogAbsDet hs E (g t)).toAdd)
      (∑ q ∈ E, X (.inl (signOrdinaryLineAxis s hs q))
        (.inl (signOrdinaryLineAxis s hs q))) 0 := by
  rw [← centralMovingPositiveRestriction_trace hs E X]
  let A : ℝ → Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ :=
    fun t ↦ ((C)⁻¹).val * (g t).val.val * (C).val
  have hA : A 0 = 1 := by
    change ((C)⁻¹).val * (g 0).val.val * (C).val = 1
    rw [hg]
    change ((C)⁻¹).val * 1 * (C).val = 1
    rw [mul_one]
    exact congrArg Subtype.val (inv_mul_cancel (C))
  have h := centralMovingLogAbsDet_hasFDerivAt hs E
  rw [← hA] at h
  exact h.comp_hasDerivAt 0 hX

end ClassicalFPP.SectionFour

