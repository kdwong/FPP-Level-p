import ClassicalFPP.SectionFourCentralOrdinaryFiberPair
import ClassicalFPP.SectionFourCentralOrdinaryTangentSupport
import ClassicalFPP.SectionFourCentralOrdinaryCompactOrthogonality
import ClassicalFPP.SplitAxisMultiplicities
import ClassicalFPP.SectionFourCentralOrdinaryNestedRadicals
import ClassicalFPP.SectionFourNestedCompactDegree

/-! The compact tangent of the central ordinary Levi belongs to the
common Cartan: each orthogonal Lie factor has dimension at most two. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private theorem skew_matrices_fin_commute {d : ℕ} (hd : d ≤ 2)
    (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.transpose = -A) (hB : B.transpose = -B) : A * B = B * A := by
  have hAd (i : Fin d) : A i i = 0 := by
    have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M i i) hA
    change A i i = -A i i at h
    linear_combination (1 / 2 : ℂ) * h
  have hBd (i : Fin d) : B i i = 0 := by
    have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M i i) hB
    change B i i = -B i i at h
    linear_combination (1 / 2 : ℂ) * h
  have hAt (i j : Fin d) : A j i = -A i j :=
    congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M i j) hA
  have hBt (i j : Fin d) : B j i = -B i j :=
    congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M i j) hB
  interval_cases d
  · ext i
    exact Fin.elim0 i
  · ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, hAd, hBd]
  · change Fin 2 → Fin 2 → ℂ at A B
    have hA00 := hAd (0 : Fin 2)
    have hA11 := hAd (1 : Fin 2)
    have hB00 := hBd (0 : Fin 2)
    have hB11 := hBd (1 : Fin 2)
    have hA10 := hAt (0 : Fin 2) 1
    have hB10 := hBt (0 : Fin 2) 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two,
        hA00, hA11, hB00, hB11, hA10, hB10] <;> ring

private theorem skew_matrices_commute {I : Type} [Fintype I] [DecidableEq I]
    (hI : Fintype.card I ≤ 2) (A B : Matrix I I ℂ)
    (hA : A.transpose = -A) (hB : B.transpose = -B) : A * B = B * A := by
  let e := Fintype.equivFin I
  let E := Matrix.reindexRingEquiv ℂ e
  have hA' : (E A).transpose = -E A := by
    have h := congrArg E hA
    rw [map_neg] at h
    change Matrix.reindex e e A.transpose = -Matrix.reindex e e A at h
    rw [← Matrix.transpose_reindex] at h
    exact h
  have hB' : (E B).transpose = -E B := by
    have h := congrArg E hB
    rw [map_neg] at h
    change Matrix.reindex e e B.transpose = -Matrix.reindex e e B at h
    rw [← Matrix.transpose_reindex] at h
    exact h
  apply E.injective
  rw [map_mul, map_mul]
  exact skew_matrices_fin_commute hI (E A) (E B) hA' hB'

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "L" => OrdinaryInduction.SRV.elementCentralizer
  (centralRegularComplexSplit s hs)
local notation "E" => centralRealOrdinaryLeviFiberLieEquiv s hs

/-- The real orthogonal change to the split-axis frame preserves skew
symmetry after complexification. -/
theorem centralRealSplitCoordinates_skew (X : g)
    (hX : (symplecticComplexification X).val.transpose =
      -(symplecticComplexification X).val) :
    (centralRealSplitCoordinates s hs X).val.transpose =
      -(centralRealSplitCoordinates s hs X).val := by
  let C := (centralRealCartanChange s hs).val.map (algebraMap ℝ ℂ)
  let Cinv := ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ ℂ)
  have hC : C.transpose * C = 1 := by
    have h := congrArg (fun A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦
      A.map (algebraMap ℝ ℂ)) (centralRealCartanChange_orthogonal s hs)
    simpa only [Matrix.map_mul, Matrix.transpose_map,
      Matrix.map_one _ (map_zero _) (map_one _)] using h
  have hleft : C * Cinv = 1 := by
    change (centralRealCartanChange s hs).val.map (algebraMap ℝ ℂ) *
      ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ ℂ) = 1
    rw [← Matrix.map_mul]
    have h := congrArg (fun K : Matrix.symplecticGroup (Fin n) ℝ ↦
      K.val.map (algebraMap ℝ ℂ)) (mul_inv_cancel (centralRealCartanChange s hs))
    simpa only [MulMemClass.coe_mul, OneMemClass.coe_one,
      Matrix.map_one _ (map_zero _) (map_one _)] using h
  have hi : Cinv = C.transpose := by
    calc
      Cinv = 1 * Cinv := (Matrix.one_mul _).symm
      _ = (C.transpose * C) * Cinv := by rw [hC]
      _ = C.transpose := by rw [Matrix.mul_assoc, hleft, Matrix.mul_one]
  rw [centralRealSplitCoordinates_matrix]
  change (Cinv * (symplecticComplexification X).val * C).transpose =
    -(Cinv * (symplecticComplexification X).val * C)
  rw [hi]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hX,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

theorem centralRealOrdinaryLeviFiberLieEquiv_skew
    (F : centralOrdinaryFiberLieAlgebras s hs)
    (hF : (symplecticComplexification ((E) F).val).val.transpose =
      -(symplecticComplexification ((E) F).val).val)
    (q : Fin (n - s)) : (F q).transpose = -(F q) := by
  have h := centralRealSplitCoordinates_skew s hs ((E) F).val hF
  rw [centralRealOrdinaryLeviFiberLieEquiv_coordinates] at h
  have hA := congrArg (fun A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ↦
    A.toBlocks₁₁) h
  change (centralOrdinaryCompactFiberAssembly s hs F).transpose =
    -(centralOrdinaryCompactFiberAssembly s hs F) at hA
  let e := (Equiv.sigmaFiberEquiv (centralSplitAxis s hs)).symm
  have hinv : Matrix.reindex e e (centralOrdinaryCompactFiberAssembly s hs F) =
      Matrix.blockDiagonal' F := (Matrix.reindex e e).apply_symm_apply _
  have hB := congrArg (Matrix.reindexRingEquiv ℂ e) hA
  rw [map_neg] at hB
  change Matrix.reindex e e (centralOrdinaryCompactFiberAssembly s hs F).transpose =
    -Matrix.reindex e e (centralOrdinaryCompactFiberAssembly s hs F) at hB
  rw [← Matrix.transpose_reindex, hinv, Matrix.blockDiagonal'_transpose,
    ← Matrix.blockDiagonal'_neg, Matrix.blockDiagonal'_inj] at hB
  exact congrFun hB q

/-- The compact part of the actual ordinary Levi is abelian. -/
theorem centralOrdinaryLevi_skew_commute (X Y : L)
    (hX : (symplecticComplexification X.val).val.transpose =
      -(symplecticComplexification X.val).val)
    (hY : (symplecticComplexification Y.val).val.transpose =
      -(symplecticComplexification Y.val).val) : ⁅X, Y⁆ = 0 := by
  let F := (E).symm X
  let H := (E).symm Y
  have hF : ∀ q, (F q).transpose = -(F q) := by
    apply centralRealOrdinaryLeviFiberLieEquiv_skew s hs F
    simpa only [F, LieEquiv.apply_symm_apply] using hX
  have hH : ∀ q, (H q).transpose = -(H q) := by
    apply centralRealOrdinaryLeviFiberLieEquiv_skew s hs H
    simpa only [H, LieEquiv.apply_symm_apply] using hY
  have hz : ⁅F, H⁆ = 0 := by
    funext q
    change F q * H q - H q * F q = 0
    apply sub_eq_zero.mpr
    apply skew_matrices_commute _ (F q) (H q) (hF q) (hH q)
    rw [centralSplitAxis_fiber_card s hs q]
    split_ifs <;> omega
  have h := congrArg (E) hz
  simpa only [map_zero, LieEquiv.map_lie, F, H, LieEquiv.apply_symm_apply] using h

variable {j b : ℕ} (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

include hpos μ hμ hlen hform in
/-- The compact tangent of the full ordinary Levi already belongs to
the common Cartan, although its full compact group can be disconnected. -/
theorem centralOriginalOrdinaryCompact_tangent_mem_commonCartan
    (D : AlgebraicGroupLieAlgebra ℂ
      (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)) :
    (centralOriginalOrdinaryAmbientPair s hs).inclusion D ∈ centralCommonCartan s hs := by
  let P := originalSymplecticCartanPair n
  let X := (centralOriginalOrdinaryAmbientPair s hs).inclusion D
  let Z := originalNativeParameterElement n (signedContent μ)
  have hXL : X ∈ L := centralOriginalOrdinaryCompact_inclusion_mem_levi
    s hs hpos μ hμ hlen hform D
  have hZC : Z ∈ centralCommonCartan s hs :=
    centralParameter_mem_commonCartan s hs (signedContent μ)
      (central_normal_content_paired_neg s hs μ hlen hform)
  have hZL : Z ∈ L :=
    ((central_joint_centralizer_iff_commonCartan s hs μ hlen hform Z).mpr hZC).1
  have hZskew : (symplecticComplexification Z).val.transpose =
      -(symplecticComplexification Z).val := by
    have htheta : complexificationLieEquiv P.theta Z = Z :=
      centralParameter_theta (signedContent μ)
    have hmatrix := symplecticComplexification_theta P.theta
      (fun Y : LieAlgebra.Symplectic.sp (Fin n) ℝ ↦ (rfl : (P.theta Y).val = -Y.val.transpose)) Z
    rw [htheta] at hmatrix
    simpa only [Matrix.transpose_neg, Matrix.transpose_transpose] using
      congrArg Matrix.transpose hmatrix
  have hcomm := centralOrdinaryLevi_skew_commute s hs
    ⟨Z, hZL⟩ ⟨X, hXL⟩ hZskew (centralOriginalOrdinaryCompact_tangent_skew s hs D)
  apply (central_joint_centralizer_iff_commonCartan s hs μ hlen hform X).mp
  exact ⟨hXL, congrArg Subtype.val hcomm⟩

/-- The actual compact-Cartan induction defining the central ordinary
discrete coefficient has degree zero. -/
theorem centralOriginalCommonCartanRelativeData_degree_zero :
    (centralOriginalCommonCartanRelativeData s hs hpos μ hμ hlen hform).degree = 0 := by
  let G := centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
  let N := centralOriginalCommonCartanRelativeData s hs hpos μ hμ hlen hform
  let P := centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform
  let R := originalContentParabolic n μ hμ
    (central_signedContent_ne_zero s hpos μ hlen hform)
  have hinf : LinearMap.range N.radicalEmbedding ⊓
      LinearMap.range P.inclusion.toLinearMap = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    obtain ⟨v, hv⟩ := hx.1
    obtain ⟨D, hD⟩ := hx.2
    have hrad : x.val ∈ R.u := by
      have h : x.val ∈ LinearMap.range
          (G.levi.incl.toLinearMap.comp N.radicalEmbedding) :=
        ⟨v, congrArg Subtype.val hv⟩
      rw [centralOriginalCommonCartanRadicalEmbedding_range] at h
      exact h.1
    have hcartan : x.val ∈ centralCommonCartan s hs := by
      rw [← hD]
      exact centralOriginalOrdinaryCompact_tangent_mem_commonCartan
        s hs hpos μ hμ hlen hform D
    have hlevi : x.val ∈ R.l := by
      rw [centralCommonCartan_eq_Levi_inf_centralizer s hs μ hlen hform] at hcartan
      exact hcartan.1
    have hz : x.val ∈ R.u.toSubmodule ⊓ R.l.toSubmodule := ⟨hrad, hlevi⟩
    rw [(parabolic_radical_levi_disjoint R).eq_bot] at hz
    change x = 0
    exact Subtype.ext hz
  change Module.finrank ℂ ↥(LinearMap.range N.radicalEmbedding ⊓
    LinearMap.range P.inclusion.toLinearMap) = 0
  rw [hinf]
  simp

end ClassicalFPP.SectionFour
