import ClassicalFPP.SectionFourCentralDualPair
import ClassicalFPP.SectionFourLemma47CompactPhase
import ClassicalFPP.SectionFourCompactMatrixCovariance
import ClassicalFPP.SectionFourOriginalMatrixHighest
import ClassicalFPP.SectionFourOriginalCompactHighestCriterion
import ClassicalFPP.SectionFourOriginalCompactRho
import ClassicalFPP.CompactTypeEquivOccurrence
import ClassicalFPP.SectionFourCentralDuality
import ClassicalFPP.SectionFourOriginalGradedCompact
import ClassicalFPP.CorestrictionTensor

/-! The actual compact highest weights and shifted norms under the
algebraic dual orientation. -/

noncomputable section

open Matrix LieAlgebra WithConv Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

variable (r : ℕ)

attribute [local instance] LieRing.ofAssociativeRing

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

local notation "A₀" => compactSymplecticCoordinateAlgebra r
local notation "A" => (ℂ ⊗[ℝ] A₀)
local notation "P" => originalSymplecticCartanPair r
local notation "D" => originalNativeCompactWeightData r
local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "F" => originalNativeCompactLieEquiv r
local notation "E" => originalCompactTangentEquiv r
local notation "J" => centralDualLie r
local notation "Φ" => centralDualCompactCoordinate r
local notation "C" => originalNativeSymplecticMatrixCoordinates r
local notation "e" => symplecticComplexification (I := Fin r)
local notation "ω" => originalNativeCompactWeight r

def centralDualCompactType {r : ℕ} (τ : CompactType (compactSymplecticCoordinateAlgebra r)) :
    CompactType (compactSymplecticCoordinateAlgebra r) :=
  corestrictCompactType (centralDualCompactCoordinate r).toCoalgHom (centralDualCompactCoordinate r).injective τ

set_option maxHeartbeats 1200000 in
private theorem centralDual_compact_tangent (X : M) :
    F ((E).symm (coordinateTangentMap (Φ).toBialgHom (E ((F).symm X)))) = -X.transpose := by
  let U := (F).symm X
  let V := (E).symm (coordinateTangentMap (Φ).toBialgHom (E U))
  have hUV : J U.val = V.val := by
    have h := centralDualPair_inclusion r (E U)
    rw [originalCompactTangentEquiv_inclusion] at h
    have hV := originalCompactTangentEquiv_inclusion r V
    have ht : E V = coordinateTangentMap (Φ).toBialgHom (E U) := (E).apply_symm_apply _
    rw [ht] at hV
    exact h.trans hV
  have hskew (Y : (P).k) : -(e Y.val).val.transpose = (e Y.val).val := by
    have h := symplecticComplexification_theta (P).theta (fun _ ↦ rfl) Y.val
    rw [(cartan_compact_iff_theta_fixed P Y.val).mp Y.property] at h
    exact h.symm
  let A₁ := (e U.val).val.toBlocks₁₁
  let B₁ := (e U.val).val.toBlocks₁₂
  have hA : -A₁.transpose = A₁ := by
    ext i j
    exact congrArg (fun m : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ ↦ m (.inl i) (.inl j)) (hskew U)
  have hcomm : Commute (e U.val).val (Matrix.J (Fin r) ℂ) := by
    have h := (e U.val).property
    change (e U.val).val ∈ skewAdjointMatricesLieSubalgebra (Matrix.J (Fin r) ℂ) at h
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at h
    change (e U.val).val.transpose * Matrix.J (Fin r) ℂ = Matrix.J (Fin r) ℂ * -(e U.val).val at h
    rw [neg_eq_iff_eq_neg.mp (hskew U), Matrix.neg_mul, Matrix.mul_neg] at h
    exact neg_injective h
  have hB : B₁.transpose = B₁ := by
    have hbl := (lemma47CompactBlocks_relation (e U.val).val hcomm).1
    ext i j
    have h := congrArg (fun m : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ ↦ m (.inr i) (.inl j))
      (hskew U)
    change -(B₁ j i) = (e U.val).val.toBlocks₂₁ i j at h
    rw [hbl] at h
    exact neg_injective h
  have hU : F U = A₁ + Complex.I • B₁ := by
    have h := lemma47NativeCompactPhase_lie U.val (hskew U)
    rw [originalNativeCompactLieEquiv_coordinates] at h
    exact h
  have hV : F V = A₁ - Complex.I • B₁ := by
    have h := lemma47NativeCompactPhase_lie V.val (hskew V)
    rw [originalNativeCompactLieEquiv_coordinates, ← hUV, centralDualLie_matrix,
      centralDualMatrix_blocks] at h
    change F V = A₁ + Complex.I • (-B₁) at h
    simpa only [smul_neg, sub_eq_add_neg] using h
  change F V = -X.transpose
  calc
    _ = A₁ - Complex.I • B₁ := hV
    _ = -(A₁ + Complex.I • B₁).transpose := by
      simp only [Matrix.transpose_add, Matrix.transpose_smul, hB, neg_add, hA, sub_eq_add_neg]
    _ = _ := congrArg (fun Y : M ↦ -Y.transpose) (hU.symm.trans ((F).apply_symm_apply X))

set_option maxHeartbeats 1200000 in
/-- In the actual native compact coordinates, the pullback of the
Lie action is the negative-transpose action. -/
theorem centralDualCompact_matrixAction {U : Type*} [AddCommGroup U] [Module ℂ U]
    (c : RationalRepresentation A₀ U) (X : M) (v : U) :
    originalCompactMatrixAction r (corestrictRationalComodule (Φ).toCoalgHom c) X v =
      originalCompactMatrixAction r c (-X.transpose) v := by
  let t := E ((F).symm X)
  have ht : E ((F).symm (-X.transpose)) = coordinateTangentMap (Φ).toBialgHom t := by
    rw [← centralDual_compact_tangent r X, (F).symm_apply_apply, (E).apply_symm_apply]
  change (letI := corestrictRationalComodule (Φ).toCoalgHom c;
    coactComponent (tangentFunctional A t) v) =
    (letI := c; coactComponent (tangentFunctional A (E ((F).symm (-X.transpose)))) v)
  rw [corestrict_coactComponent, ht, coordinateTangentMap_functional (Φ).toBialgHom t] <;> rfl

private def centralReverseMatrix : M :=
  (Fin.revPerm : Equiv.Perm (Fin r)).permMatrix ℂ

private theorem centralReverseMatrix_square : centralReverseMatrix r * centralReverseMatrix r = 1 := by
  have h : (Fin.revPerm : Equiv.Perm (Fin r)) * Fin.revPerm = 1 := Equiv.ext Fin.rev_rev
  rw [centralReverseMatrix, ← Matrix.permMatrix_mul, h, Matrix.permMatrix_one]

private def centralReverseUnit : Matrix.GeneralLinearGroup (Fin r) ℂ where
  val := centralReverseMatrix r
  inv := centralReverseMatrix r
  val_inv := centralReverseMatrix_square r
  inv_val := centralReverseMatrix_square r

private theorem centralReverseMatrix_conj (X : M) :
    centralReverseMatrix r * X * centralReverseMatrix r = X.submatrix Fin.rev Fin.rev := by
  unfold centralReverseMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simp [Matrix.submatrix_apply, Fin.revPerm_symm]

/-- Reversal after negative transpose gives the highest weight of the
actual twisted compact type, with the vector obtained by the
permutation point of the original complexified compact group. -/
theorem centralDualCompact_highest
    (τ : CompactType A₀) (α : Fin r → ℂ) (hα : (D).IsHighestWeight τ (ω α)) :
    (D).IsHighestWeight (centralDualCompactType τ) (ω (fun i ↦ -α i.rev)) := by
  obtain ⟨v, hv, hd, hn⟩ := originalCompactMatrixAction_hasHighestWeight_complex r τ α hα
  let s := centralReverseUnit r
  let q := lemma47NativePointOfMatrix r s
  let u := atPoint q.ofConv τ.action v
  have hu : u ≠ 0 := by
    intro hz
    have hk := atPoint_convMul τ.action q⁻¹ q v
    rw [inv_mul_cancel, atPoint_convOne, ← show u = atPoint q.ofConv τ.action v from rfl,
      hz, map_zero] at hk
    exact hv hk
  have hcov (X : M) :
      originalCompactMatrixAction r (centralDualCompactType τ).action X u =
        atPoint q.ofConv τ.action
          (originalCompactMatrixAction r τ.action ((-X.transpose).submatrix Fin.rev Fin.rev) v) := by
    change originalCompactMatrixAction r (corestrictRationalComodule (Φ).toCoalgHom τ.action) X u = _
    rw [centralDualCompact_matrixAction]
    let Y := (-X.transpose).submatrix Fin.rev Fin.rev
    have hy : s.val * Y * (s⁻¹).val = -X.transpose := by
      change centralReverseMatrix r * Y * centralReverseMatrix r = _
      rw [centralReverseMatrix_conj]
      ext i j
      simp [Y, Matrix.submatrix_apply]
    change originalCompactMatrixAction r τ.action (-X.transpose) u =
      atPoint q.ofConv τ.action (originalCompactMatrixAction r τ.action Y v)
    calc
      _ = originalCompactMatrixAction r τ.action (s.val * Y * (s⁻¹).val) u :=
        congrArg (fun H : M ↦ originalCompactMatrixAction r τ.action H u) hy.symm
      _ = _ := originalCompactMatrixAction_conjugate_atPoint r τ.action s Y v
  apply originalCompactType_highest_of_matrix_equations r (centralDualCompactType τ)
    (fun i ↦ -α i.rev) u hu
  · intro a
    rw [hcov]
    have ha : (-(Matrix.diagonal a).transpose).submatrix Fin.rev Fin.rev =
        Matrix.diagonal (fun i ↦ -a i.rev) := by
      ext i j
      by_cases h : i = j <;>
        simp [Matrix.submatrix_apply, Matrix.diagonal_apply, h, Fin.rev_inj]
    rw [ha, hd, map_smul]
    congr 1
    exact Fintype.sum_equiv Fin.revPerm _ _ (fun i ↦ by
      simp only [Fin.revPerm_apply, Fin.rev_rev, mul_neg, neg_mul])
  · intro X hX
    rw [hcov]
    let Y := (-X.transpose).submatrix Fin.rev Fin.rev
    have hY (i j : Fin r) (hij : j ≤ i) : Y i j = 0 := by
      change -X j.rev i.rev = 0
      rw [hX _ _ (Fin.rev_le_rev.mpr hij), neg_zero]
    have hy : originalCompactMatrixAction r τ.action Y v = 0 := by
      nth_rw 1 [Matrix.matrix_eq_sum_single Y]
      rw [map_sum, LinearMap.sum_apply]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_sum, LinearMap.sum_apply]
      apply Finset.sum_eq_zero
      intro j _
      rw [show Matrix.single i j (Y i j) = Y i j • Matrix.single i j 1 by
        ext a b; simp [Matrix.single_apply], map_smul, LinearMap.smul_apply]
      by_cases hij : i < j
      · rw [hn i j hij, smul_zero]
      · rw [hY i j (le_of_not_gt hij), zero_smul]
    rw [hy, map_zero] <;> rfl

local notation "ξ" => originalNativeCompactWeightCoordinates r

def centralDualCompactWeight (β : Module.Dual ℂ (originalNativeCompactCartan r)) :
    Module.Dual ℂ (originalNativeCompactCartan r) :=
  ω (fun i ↦ -ξ β i.rev)

theorem centralDualCompactWeight_coordinates (β : Module.Dual ℂ (originalNativeCompactCartan r)) :
    ξ (centralDualCompactWeight r β) = fun i ↦ -ξ β i.rev :=
  originalNativeCompactWeight_coordinates r _

theorem centralDualCompact_highestWeight
    (τ : CompactType A₀) (β : Module.Dual ℂ (originalNativeCompactCartan r))
    (hβ : (D).IsHighestWeight τ β) :
    (D).IsHighestWeight (centralDualCompactType τ) (centralDualCompactWeight r β) := by
  have h : ω (ξ β) = β := by
    apply originalNativeCompactWeightCoordinates_injective
    rw [originalNativeCompactWeight_coordinates]
  exact centralDualCompact_highest r τ (ξ β) (h.symm ▸ hβ)

set_option maxHeartbeats 1200000 in
theorem centralDualCompactWeight_cost (β : Module.Dual ℂ (originalNativeCompactCartan r)) :
    (D).cost (centralDualCompactWeight r β) = (D).cost β := by
  let ρ : Module.Dual ℂ (originalNativeCompactCartan r) := (D).rho
  have hρ (i : Fin r) : ξ ρ i = -ξ ρ i.rev := by
    change ξ (D).rho i = -ξ (D).rho i.rev
    rw [originalNativeCompact_rho_coordinates, originalNativeCompact_rho_coordinates]
    have h : i.rev.val + i.val + 1 = r := by
      simp only [Fin.val_rev]
      omega
    have h' : (i.rev.val : ℂ) + (i.val : ℂ) + 1 = (r : ℂ) := by exact_mod_cast h
    rw [← h']
    ring
  have hsum (i : Fin r) :
      ξ (centralDualCompactWeight r β + (2 : ℕ) • ρ) i =
        -ξ (β + (2 : ℕ) • ρ) i.rev := by
    simp only [map_add, map_nsmul, Pi.add_apply, centralDualCompactWeight_coordinates]
    change -ξ β i.rev + (2 : ℕ) • ξ ρ i = -(ξ β i.rev + (2 : ℕ) • ξ ρ i.rev)
    simp only [hρ i, two_nsmul, neg_add]
  unfold CompactWeightData.cost
  change originalNativeCompactWeightForm r
      (centralDualCompactWeight r β + (2 : ℕ) • ρ) (centralDualCompactWeight r β + (2 : ℕ) • ρ) =
    originalNativeCompactWeightForm r (β + (2 : ℕ) • ρ) (β + (2 : ℕ) • ρ)
  rw [originalNativeCompactWeightForm_apply, originalNativeCompactWeightForm_apply]
  simp only [dotProduct, Pi.star_apply, hsum, star_neg, neg_mul_neg]
  congr 1
  exact Fintype.sum_equiv Fin.revPerm _ _ (fun _ ↦ rfl)

private theorem centralDualCompactType_twice (τ : CompactType A₀) :
    centralDualCompactType (centralDualCompactType τ) = τ := by
  have hφ : (Φ).symm = Φ := DFunLike.ext _ _ fun x ↦ by
    change (Φ).symm x = Φ x
    exact (congrArg (fun y ↦ (Φ).symm y) (centralDualCompactCoordinate_involutive r x).symm).trans
      ((Φ).symm_apply_apply (Φ x))
  have hc :
      corestrictRationalComodule (Φ).toCoalgHom (corestrictRationalComodule (Φ).toCoalgHom τ.action) =
        τ.action := by
    change corestrictRationalComodule (Φ).toBialgHom.toCoalgHom
      (corestrictRationalComodule (Φ).toBialgHom.toCoalgHom τ.action) = τ.action
    simpa only [hφ] using corestrictRationalComodule_equiv_cancel Φ τ.action
  have action_ext (σ τ' : CompactType A₀) (hd : σ.dim = τ'.dim) (ha : HEq σ.action τ'.action) :
      σ = τ' := by
    cases σ
    cases τ'
    cases hd
    cases ha
    rfl
  exact action_ext _ _ rfl (heq_of_eq hc)

/-- The exact lowest type retains its minimal shifted norm under the
duality of the original rational compact pair. -/
theorem centralDualCompact_lowest {U : Type*} [AddCommGroup U] [Module ℂ U]
    (c : RationalRepresentation A₀ U) (τ : CompactType A₀) (hτ : (D).IsLowest c τ) :
    (D).IsLowest (corestrictRationalComodule (Φ).toCoalgHom c) (centralDualCompactType τ) := by
  obtain ⟨hocc, β, hβ, hmin⟩ := hτ
  refine ⟨(compactType_occurs_corestrict_iff (Φ).toCoalgHom (Φ).injective τ c).mpr hocc,
    centralDualCompactWeight r β, centralDualCompact_highestWeight r τ β hβ, ?_⟩
  intro σ ν hσ hν
  obtain ⟨σ₀, hσ₀, he⟩ := compactType_descends_of_occurs_corestrict (Φ).toCoalgHom (Φ).injective c σ hσ
  have hν' := centralDualCompact_highestWeight r σ ν hν
  have he' : centralDualCompactType σ = σ₀ := by
    rw [← he]
    exact centralDualCompactType_twice r σ₀
  rw [he'] at hν'
  calc
    _ = (D).cost β := centralDualCompactWeight_cost r β
    _ ≤ (D).cost (centralDualCompactWeight r ν) := hmin σ₀ _ hσ₀ hν'
    _ = (D).cost ν := centralDualCompactWeight_cost r ν

theorem centralDualCompact_highest_integral
    (τ : CompactType A₀) (μ : Fin r → ℤ)
    (h : (D).IsHighestWeight τ (ω (fun i ↦ (μ i : ℂ)))) :
    (D).IsHighestWeight (centralDualCompactType τ) (ω (fun i ↦ (dualWeight μ i : ℂ))) := by
  simpa only [dualWeight, Int.cast_neg] using centralDualCompact_highest r τ (fun i ↦ (μ i : ℂ)) h

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
def centralReverseCompactPoint : WithConv (A →ₐ[ℂ] ℂ) :=
  lemma47NativePointOfMatrix r (centralReverseUnit r)

local notation "R" => centralReverseCompactPoint r

/-- After applying the dual involution, the reversing compact point
expresses the transported grading in the original decreasing coordinates. -/
def centralDualOrderedLie : g ≃ₗ⁅ℂ⁆ g :=
  (J).trans (atPointLieEquiv (R).ofConv (P).adjoint (P).preservesBracket)

set_option maxHeartbeats 1200000 in
/-- In native compact coordinates the ordered dual sends the entry
at $(i,j)$ to the negative of the entry at $(j^{\mathrm{rev}},i^{\mathrm{rev}})$. -/
theorem centralDualOrdered_compact_matrix (U V : (P).k)
    (hV : V.val = centralDualOrderedLie r U.val) :
    F V = Matrix.of (fun i j ↦ -F U j.rev i.rev) := by
  let W := (E).symm (coordinateTangentMap (Φ).toBialgHom (E U))
  have hW : W.val = J U.val := by
    have hi := originalCompactTangentEquiv_inclusion r W
    rw [show E W = coordinateTangentMap (Φ).toBialgHom (E U) from (E).apply_symm_apply _] at hi
    rw [← centralDualPair_inclusion, originalCompactTangentEquiv_inclusion] at hi
    exact hi.symm
  have hFW : F W = -(F U).transpose := by
    simpa only [W, LieEquiv.symm_apply_apply] using centralDual_compact_tangent r (F U)
  have hAdj := (C).adjoint R W.val
  change ((C).lie (atPoint (R).ofConv (P).adjoint W.val)).val = _ at hAdj
  have he : atPoint (R).ofConv (P).adjoint W.val = V.val := by
    rw [hW, hV, centralDualOrderedLie, LieEquiv.trans_apply, atPointLieEquiv_apply]
  rw [he, originalNativeCompactLieEquiv_coordinates,
    originalNativeCompactLieEquiv_coordinates, centralReverseCompactPoint,
    lemma47NativePointOfMatrix_apply] at hAdj
  have hm := congrArg (fun X : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ ↦ X.toBlocks₁₁) hAdj
  let s := centralReverseUnit r
  change (symplecticLeviMatrix (F V)).toBlocks₁₁ =
    (symplecticLeviGroupMatrix s * symplecticLeviMatrix (F W) *
      symplecticLeviGroupMatrix s⁻¹).toBlocks₁₁ at hm
  have hval : s.val = centralReverseMatrix r := rfl
  have hinv : (s⁻¹).val = centralReverseMatrix r := rfl
  simp only [symplecticLeviGroupMatrix, symplecticLeviMatrix, hval, hinv,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    Matrix.toBlocks_fromBlocks₁₁] at hm
  rw [hm, centralReverseMatrix_conj, hFW]
  rfl

theorem centralReversePoint_parameter (c : Fin r → ℝ) :
    atPoint (R).ofConv (P).adjoint (originalNativeParameterElement r c) =
      originalNativeParameterElement r (fun i ↦ c i.rev) := by
  let s := centralReverseUnit r
  let a : Fin r → ℂ := fun i ↦ (c i : ℂ)
  apply (C).lie.injective
  apply Subtype.ext
  change ((C).lie (atPoint (R).ofConv (P).adjoint (originalNativeParameterElement r c))).val =
    ((C).lie (originalNativeParameterElement r (fun i ↦ c i.rev))).val
  have h := (C).adjoint R (originalNativeParameterElement r c)
  change ((C).lie (atPoint (R).ofConv (P).adjoint (originalNativeParameterElement r c))).val = _ at h
  rw [h, originalNativeParameterElement_coordinates, originalNativeParameterElement_coordinates,
    centralReverseCompactPoint, lemma47NativePointOfMatrix_apply]
  have hm : centralReverseMatrix r * Matrix.diagonal a * centralReverseMatrix r =
      Matrix.diagonal (fun i ↦ a i.rev) := by
    rw [centralReverseMatrix_conj]
    ext i j
    by_cases he : i = j <;>
      simp [Matrix.diagonal_apply, Matrix.submatrix_apply, he, Fin.rev_inj]
  have ht : (centralReverseMatrix r).transpose = centralReverseMatrix r := by
    rw [centralReverseMatrix, Matrix.transpose_permMatrix]
    rfl
  change symplecticLeviGroupMatrix s * symplecticLeviMatrix (Matrix.diagonal a) *
    symplecticLeviGroupMatrix s⁻¹ = symplecticLeviMatrix (Matrix.diagonal (fun i ↦ a i.rev))
  have hval : s.val = centralReverseMatrix r := rfl
  have hinv : (s⁻¹).val = centralReverseMatrix r := rfl
  simp only [symplecticLeviGroupMatrix, symplecticLeviMatrix, inv_inv,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_zero,
    Matrix.diagonal_transpose, hval, hinv, ht, Matrix.mul_neg, Matrix.neg_mul, hm]

theorem centralDualOrderedLie_parameter (c : Fin r → ℝ) :
    centralDualOrderedLie r (originalNativeParameterElement r c) =
      originalNativeParameterElement r (fun i ↦ -c i.rev) := by
  rw [centralDualOrderedLie, LieEquiv.trans_apply, centralDualLie_parameterElement, map_neg,
    atPointLieEquiv_apply, centralReversePoint_parameter, ← originalNativeParameterElement_neg]
  rfl

/-- The fine grading of the dual lowest weight is the transport of the
original fine grading by the specified real-pair automorphism. -/
theorem centralDualOrderedLie_contentGrading (μ : Fin r → ℤ) :
    centralDualOrderedLie r (originalContentGrading μ) = originalContentGrading (dualWeight μ) := by
  unfold originalContentGrading
  rw [centralDualOrderedLie_parameter]
  congr 1
  funext i
  exact (dualWeight_signedContent μ i).symm

private theorem centralDualOrderedLie_gradingPart (c : Fin r → ℝ) (U : Set ℂ) :
    (originalGradingPart r c U).map (centralDualOrderedLie r).toLinearMap =
      originalGradingPart r (fun i ↦ -c i.rev) U := by
  let T := centralDualOrderedLie r
  let c' : Fin r → ℝ := fun i ↦ -c i.rev
  have hT : T (originalNativeParameterElement r c) = originalNativeParameterElement r c' :=
    centralDualOrderedLie_parameter r c
  have h (z : ℂ) : ((originalCompactGradingAction r c).eigenspace z).map T.toLinearMap =
      (originalCompactGradingAction r c').eigenspace z := by
    ext x
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      apply Module.End.mem_eigenspace_iff.mpr
      have hy' : ⁅originalNativeParameterElement r c, y⁆ = z • y :=
        Module.End.mem_eigenspace_iff.mp hy
      change ⁅originalNativeParameterElement r c', T y⁆ = z • T y
      simpa only [LieEquiv.map_lie, map_smul, hT] using congrArg T hy'
    · intro hx
      refine ⟨T.symm x, ?_, T.apply_symm_apply x⟩
      apply Module.End.mem_eigenspace_iff.mpr
      have hx' : ⁅originalNativeParameterElement r c', x⁆ = z • x :=
        Module.End.mem_eigenspace_iff.mp hx
      apply T.injective
      change T ⁅originalNativeParameterElement r c, T.symm x⁆ = T (z • T.symm x)
      simpa only [LieEquiv.map_lie, map_smul, hT, LieEquiv.apply_symm_apply] using hx'
  change (⨆ z ∈ U, (originalCompactGradingAction r c).eigenspace z).map T.toLinearMap =
    ⨆ z ∈ U, (originalCompactGradingAction r c').eigenspace z
  simp only [Submodule.map_iSup, h]

/-- The fine Levi, parabolic and radical for the dual row are the
images of the original subalgebras under the same Lie equivalence. -/
theorem centralDualOrderedLie_content_subalgebras (μ : Fin r → ℤ) :
    (originalGradedParabolic r (signedContent μ)).map (centralDualOrderedLie r).toLieHom =
      originalGradedParabolic r (signedContent (dualWeight μ)) ∧
    (originalGradedLevi r (signedContent μ)).map (centralDualOrderedLie r).toLieHom =
      originalGradedLevi r (signedContent (dualWeight μ)) ∧
    (originalGradedRadical r (signedContent μ)).map (centralDualOrderedLie r).toLieHom =
      originalGradedRadical r (signedContent (dualWeight μ)) := by
  have hcontent : signedContent (dualWeight μ) = fun i ↦ -signedContent μ i.rev :=
    funext (dualWeight_signedContent μ)
  refine ⟨?_, ?_, ?_⟩ <;> apply LieSubalgebra.toSubmodule_injective
  · change (originalGradedParabolic r (signedContent μ)).toSubmodule.map
      (centralDualOrderedLie r).toLinearMap = _
    rw [originalGradedParabolic_eq_gradingPart, originalGradedParabolic_eq_gradingPart,
      centralDualOrderedLie_gradingPart, hcontent]
  · change (originalGradedLevi r (signedContent μ)).toSubmodule.map
      (centralDualOrderedLie r).toLinearMap = _
    rw [originalGradedLevi_eq_gradingPart, originalGradedLevi_eq_gradingPart,
      centralDualOrderedLie_gradingPart, hcontent]
  · change (originalGradedRadical r (signedContent μ)).toSubmodule.map
      (centralDualOrderedLie r).toLinearMap = _
    rw [originalGradedRadical_eq_gradingPart, originalGradedRadical_eq_gradingPart,
      centralDualOrderedLie_gradingPart, hcontent]

end ClassicalFPP.SectionFour
