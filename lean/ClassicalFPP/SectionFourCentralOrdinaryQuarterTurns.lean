import ClassicalFPP.SectionFourCentralSplitDimension
import ClassicalFPP.SectionFourTrivialSignedLevi
import ClassicalFPP.SectionSixWeightedUnitary
import ClassicalFPP.SectionFourCompactPointsEquivalence
import ClassicalFPP.ComplexPointHom
import ClassicalFPP.SectionFourOriginalCompactStabilizer
import ClassicalFPP.SectionFourCompactAdjointBracket
import ClassicalFPP.SectionFourCentralOrdinaryCompactEqualBlocks
import ClassicalFPP.SectionFourCentralOrdinaryCompactPair
import ClassicalFPP.RealSplitCentralizer
import ClassicalFPP.OrdinaryConjugateGeometry
import ClassicalFPP.SectionFourCentralOrdinaryInductionGeometry
import ClassicalFPP.SectionFourOrdinaryDiagonalCompactSeparation
import ClassicalFPP.PointTangentConjugation
import ClassicalFPP.CartanPointInducingCompact

/-! The chosen compact quarter turns preserve the paired frame and
the fine grading while changing the signs of the split exponents. -/

noncomputable section

set_option quotPrecheck false
set_option Elab.async false
set_option maxErrors 1
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open Matrix LieAlgebra Langlands.RealCoveringGroups WithConv
open ClassicalFPP.RationalComodule
open ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
set_option allowUnsafeReducibility true in
attribute [local reducible] originalNativeCompactWeightData

variable {n s : ℕ} (hs : 2 * s ≤ n)
variable (x : centralSplitFunctions s hs)

local notation "ε" => (fun i : Fin n ↦ decide (x.val i < 0))
local notation "M" => splitFlagSignChangeMatrix ε
local notation "A" => centralPairedMatrix s hs
local notation "C" => Matrix.diagonal (fun i : Fin n ↦ if ε i then (0 : ℝ) else 1)
local notation "S" => Matrix.diagonal (fun i : Fin n ↦ if ε i then (1 : ℝ) else 0)

/-- A quarter turn is applied simultaneously on the two axes of each
discrete plane. Thus the turn is defined on the original mixed frame. -/
theorem centralOrdinaryQuarterTurns_paired (i : Fin n) :
    ε (centralPairedAxes s hs i) = ε i := by
  change decide (x.val (centralPairedAxes s hs i) < 0) = decide (x.val i < 0)
  rw [x.property i]

/-- The blockwise quarter turns commute with the change from the
ordinary diagonal frame to the mixed split frame. -/
theorem centralOrdinaryQuarterTurns_commute_frame :
    Commute M (centralRealCartanChange s hs).val := by
  have hc : A * C = C * A := centralPairedMatrix_diagonal_commute s hs _
    (fun i ↦ by rw [centralOrdinaryQuarterTurns_paired hs x i])
  have hS : A * S = S * A := centralPairedMatrix_diagonal_commute s hs _
    (fun i ↦ by rw [centralOrdinaryQuarterTurns_paired hs x i])
  change Commute (Matrix.fromBlocks C (-S) S C)
    (RealMixedCartan.change (centralPairedMatrix s hs))
  unfold Commute SemiconjBy RealMixedCartan.change
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_one, Matrix.one_mul, neg_neg, hc, hS]
  congr 1 <;> abel

/-- The same turns fix the actual compact grading. -/
theorem centralOrdinaryQuarterTurns_commute_rotation (c : Fin n → ℝ) :
    Commute M (weightedRotation c) := by
  let D := Matrix.diagonal c
  have hc : C * D = D * C := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i ↦ mul_comm _ _)
  have hS : S * D = D * S := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i ↦ mul_comm _ _)
  change Matrix.fromBlocks C (-S) S C * Matrix.fromBlocks 0 (-D) D 0 =
    Matrix.fromBlocks 0 (-D) D 0 * Matrix.fromBlocks C (-S) S C
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    zero_add, add_zero, Matrix.neg_mul, Matrix.mul_neg, neg_zero, neg_neg, hc, hS]

/-- In the normalized frame the fine and split grades are carried
simultaneously by the same real compact point. -/
theorem centralOrdinaryQuarterTurns_split (x : centralSplitFunctions s hs) :
    let y : Fin n → ℝ := fun i ↦ |x.val i|
    (splitFlagSignChange (fun i ↦ decide (x.val i < 0))).val *
      Matrix.diagonal (OrdinaryInduction.splitDiagonalWeights x.val) *
        (splitFlagSignChange (fun i ↦ decide (x.val i < 0)))⁻¹.val =
      Matrix.diagonal (OrdinaryInduction.splitDiagonalWeights y) :=
  splitFlagSignChange_conjugates_diagonal x.val


/-- The matrix of the change of split coordinates is the evaluation
of an actual real point of the original compact group. -/
def centralOrdinaryQuarterTurns_point :
    WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₐ[ℂ] ℂ) :=
  complexPointHom (compactSymplecticCoordinateAlgebra n)
    (toConv (compactCoordinateEval n M (splitFlagSignChange ε).property
      ((Matrix.mem_orthogonalGroup_iff' _ _).mp (splitFlagSignChange_orthogonal ε))))

theorem centralOrdinaryQuarterTurns_point_matrix :
    (compactComplexDefiningMatrix n).map (centralOrdinaryQuarterTurns_point hs x).ofConv =
      (M).map Complex.ofRealHom := by
  ext i j
  simp only [centralOrdinaryQuarterTurns_point, compactComplexDefiningMatrix, Matrix.map_apply]
  rw [complexPointHom_apply]
  change complexPoint _ _ ((1 : ℂ) ⊗ₜ[ℝ] compactSymplecticGenericMatrix n i j) = _
  rw [complexPoint_tmul, one_mul]
  exact congrArg Complex.ofReal
    (congrArg (fun X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦ X i j)
      (compactCoordinateEval_matrix n M (splitFlagSignChange ε).property
        ((Matrix.mem_orthogonalGroup_iff' _ _).mp (splitFlagSignChange_orthogonal ε))))


private theorem commute_rightInverse
    {R : Type*} [Monoid R] {m a b : R}
    (h : Commute m a) (hab : a * b = 1) (hba : b * a = 1) :
    Commute m b := by
  change m * b = b * m
  calc
    m * b = b * (a * m) * b := by rw [← mul_assoc b a m, hba, one_mul]
    _ = b * (m * a) * b := by rw [h.eq]
    _ = b * m := by rw [← mul_assoc b m a, mul_assoc (b * m), hab, mul_one]

local notation "k" => centralOrdinaryQuarterTurns_point hs x
local notation "P" => originalSymplecticCartanPair n
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "rO" => centralOriginalOrdinaryComplexRestriction s hs

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ g := isKilling_complexification

/-- The selected simultaneous sign change on the real split space,
including its action on all split directions other than the grade. -/
def centralOrdinaryQuarterTurns_realSplit : centralSplitFunctions s hs ≃ₗ[ℝ] centralSplitFunctions s hs where
  toFun y := ⟨fun i ↦ if ε i then -y.val i else y.val i,
    fun i ↦ by
      dsimp only
      simp only [x.property i, y.property i]⟩
  invFun y := ⟨fun i ↦ if ε i then -y.val i else y.val i,
    fun i ↦ by
      dsimp only
      simp only [x.property i, y.property i]⟩
  left_inv y := by
    ext i
    change (if ε i then -(if ε i then -y.val i else y.val i)
      else if ε i then -y.val i else y.val i) = y.val i
    cases h : ε i <;> simp [h]
  right_inv y := by
    ext i
    change (if ε i then -(if ε i then -y.val i else y.val i)
      else if ε i then -y.val i else y.val i) = y.val i
    cases h : ε i <;> simp [h]
  map_add' y z := by
    ext i
    change (if ε i then -(y.val i + z.val i) else y.val i + z.val i) =
      (if ε i then -y.val i else y.val i) + (if ε i then -z.val i else z.val i)
    cases h : ε i <;> simp [h, neg_add, add_comm]
  map_smul' a y := by
    ext i
    change (if ε i then -(a * y.val i) else a * y.val i) =
      a * (if ε i then -y.val i else y.val i)
    cases h : ε i <;> simp [h]

theorem centralOrdinaryQuarterTurns_realSplit_grade (i : Fin n) :
    (centralOrdinaryQuarterTurns_realSplit hs x x).val i = |x.val i| := by
  change (if ε i then -x.val i else x.val i) = |x.val i|
  by_cases h : x.val i < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (le_of_not_gt h)]

/-- Conjugation by the quarter turns on the actual complexified Lie
algebra, with the identical real split coordinate change. -/
theorem centralOrdinaryQuarterTurns_adjoint_split (y : centralSplitFunctions s hs) :
    atPoint (k).ofConv (P).pairCoordinates.adjoint ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs y) =
      (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs (centralOrdinaryQuarterTurns_realSplit hs x y) := by
  let z := centralOrdinaryQuarterTurns_realSplit hs x y
  let F := centralRealCartanChange s hs
  let W := F.val
  let W' := F⁻¹.val
  let N := compactSymplecticDefiningPoints n
  have hm : (N k).val.val = (M).map Complex.ofRealHom := by
    rw [compactSymplecticDefiningPoints_matrix, centralOrdinaryQuarterTurns_point_matrix]
  have hinv : (N k).val.val * (N k⁻¹).val.val = 1 :=
    congrArg (fun X ↦ X.val.val)
      ((map_mul N k k⁻¹).symm.trans ((congrArg N (mul_inv_cancel k)).trans (map_one N)))
  have hW : Commute M W := centralOrdinaryQuarterTurns_commute_frame hs x
  have hW' : Commute M W' := commute_rightInverse hW
    (congrArg Subtype.val (mul_inv_cancel F)) (congrArg Subtype.val (inv_mul_cancel F))
  have hy (d : centralSplitFunctions s hs) : (centralRealSplitLinear s hs d).val =
      W * RealMixedCartan.splitDiagonal (Matrix.diagonal d.val) * W' :=
    (centralRealCartanChange_split s hs d.val d.property).symm
  have hz : M * RealMixedCartan.splitDiagonal (Matrix.diagonal y.val) =
      RealMixedCartan.splitDiagonal (Matrix.diagonal z.val) * M := by
    have h := splitFlagSignChange_diagonal ε y.val
    have hdiag (d : Fin n → ℝ) :
        Matrix.diagonal (OrdinaryInduction.splitDiagonalWeights d) =
          RealMixedCartan.splitDiagonal (Matrix.diagonal d) := by
      ext (i | i) (j | j) <;> by_cases hij : i = j <;>
        simp [OrdinaryInduction.splitDiagonalWeights, RealMixedCartan.splitDiagonal,
          Matrix.fromBlocks, Matrix.diagonal_apply, hij]
    have hzv : z.val = fun i ↦ if ε i then -y.val i else y.val i := rfl
    rw [hzv]
    simpa only [hdiag, splitFlagSignChange] using h
  have h : M * (centralRealSplitLinear s hs y).val =
      (centralRealSplitLinear s hs z).val * M := by
    rw [hy, hy]
    calc
      M * (W * RealMixedCartan.splitDiagonal (Matrix.diagonal y.val) * W') =
          W * (M * RealMixedCartan.splitDiagonal (Matrix.diagonal y.val)) * W' := by
            simp only [← mul_assoc, hW.eq]
      _ = (W * RealMixedCartan.splitDiagonal (Matrix.diagonal z.val) * W') * M := by
        rw [hz]
        simp only [mul_assoc, hW'.eq]
  apply (symplecticComplexification (I := Fin n)).injective
  apply Subtype.ext
  change (symplecticComplexification (atPoint (k).ofConv (compactOriginalAdjoint n)
      ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs y))).val =
    (symplecticComplexification ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs z)).val
  rw [compactOriginalAdjoint_atPoint, symplecticComplexification_tmul,
    symplecticComplexification_tmul, one_smul, one_smul, hm]
  change (M).map Complex.ofRealHom * (centralRealSplitLinear s hs y).val.map Complex.ofRealHom *
      (N k⁻¹).val.val = (centralRealSplitLinear s hs z).val.map Complex.ofRealHom
  rw [← Matrix.map_mul, h, Matrix.map_mul, mul_assoc, ← hm, hinv, mul_one]

/-- The point inducing the coordinate change is itself in the actual
fine compact Levi. -/
theorem centralOrdinaryQuarterTurns_lifts_fine (c : Fin n → ℝ) :
    ∃ q : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c) →ₐ[ℂ] ℂ,
      q.comp (compactLeviComplexRestriction n c).toAlgHom = (k).ofConv := by
  apply exists_compactLeviComplex_factor n c (k).ofConv
  rw [centralOrdinaryQuarterTurns_point_matrix]
  exact (centralOrdinaryQuarterTurns_commute_rotation hs x c).map (Complex.ofRealHom.mapMatrix)


private theorem quarterTurnBlocks_commute {R : Type} [CommRing R]
    (π : Fin n → Fin (n - s)) (e : Fin n → Bool) (D : Matrix (Fin n) (Fin n) R)
    (he : ∀ i j, π i = π j → e i = e j)
    (hD : ∀ i j, π i ≠ π j → D i j = 0) :
    Commute
      (Matrix.fromBlocks (Matrix.diagonal (fun i ↦ if e i then (0 : R) else 1))
        (-Matrix.diagonal (fun i ↦ if e i then (1 : R) else 0))
        (Matrix.diagonal (fun i ↦ if e i then (1 : R) else 0))
        (Matrix.diagonal (fun i ↦ if e i then (0 : R) else 1)))
      (Matrix.fromBlocks D 0 0 D) := by
  have hd (a : Fin n → R) (ha : ∀ i j, π i = π j → a i = a j) :
      Commute (Matrix.diagonal a) D := by
    show Matrix.diagonal a * D = D * Matrix.diagonal a
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hij : π i = π j
    · rw [ha i j hij, mul_comm]
    · rw [hD i j hij, zero_mul, mul_zero]
  have hc := hd (fun i ↦ if e i then (0 : R) else 1)
    (fun i j hij ↦ congrArg (fun a : Bool ↦ if a then (0 : R) else 1) (he i j hij))
  have hs' := hd (fun i ↦ if e i then (1 : R) else 0)
    (fun i j hij ↦ congrArg (fun a : Bool ↦ if a then (1 : R) else 0) (he i j hij))
  show _ * _ = _ * _
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
    Matrix.neg_mul, Matrix.mul_neg, neg_zero, hc.eq, hs'.eq]

/-- The matrix commutation is uniform in the real-algebra point. -/
private theorem centralQuarterTurn_realPoint_commute
    (p : centralOriginalOrdinaryCompactCoordinateAlgebra s hs →ₐ[ℝ] ℂ) :
    Commute ((M).map Complex.ofRealHom)
      ((centralOriginalOrdinaryGenericMatrix s hs).map p) := by
  let O₀ := centralOriginalOrdinaryCompactCoordinateAlgebra s hs
  let M₀ := (centralOriginalOrdinaryGenericMatrix s hs).map p
  let W := (centralRealCartanChange s hs).val.map (algebraMap ℝ ℂ)
  let W' := ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ ℂ)
  let X := W' * M₀ * W
  let L := X.toBlocks₁₁
  let m := (M).map Complex.ofRealHom
  let X₀ := (((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O₀)) *
    centralOriginalOrdinaryGenericMatrix s hs *
    ((centralRealCartanChange s hs).val.map (algebraMap ℝ O₀))
  have hmap (Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
      (Y.map (algebraMap ℝ O₀)).map p = Y.map (algebraMap ℝ ℂ) := by
    ext i j
    exact p.commutes (Y i j)
  have hXE : X₀.map p = X := by
    simp only [X₀, X, W, W', M₀, Matrix.map_mul, hmap]
  have hLmap : X₀.toBlocks₁₁.map p = L := by
    ext i j
    exact congrArg (fun Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ↦
      Y (.inl i) (.inl j)) hXE
  have hXblock : X = Matrix.fromBlocks L 0 0 L := by
    have h := congrArg (fun Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O₀ ↦ Y.map p)
      (centralOriginalOrdinaryCompact_repeated_positive_block s hs)
    change X₀.map p = (Matrix.fromBlocks X₀.toBlocks₁₁ 0 0 X₀.toBlocks₁₁).map p at h
    simpa only [hXE, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero p), hLmap] using h
  have hWW' : W * W' = 1 := by
    rw [← Matrix.map_mul]
    exact (congrArg (fun Z : Matrix.symplecticGroup (Fin n) ℝ ↦ Z.val.map (algebraMap ℝ ℂ))
      (mul_inv_cancel (centralRealCartanChange s hs))).trans (Matrix.map_one _ (map_zero _) (map_one _))
  have hW'W : W' * W = 1 := by
    rw [← Matrix.map_mul]
    exact (congrArg (fun Z : Matrix.symplecticGroup (Fin n) ℝ ↦ Z.val.map (algebraMap ℝ ℂ))
      (inv_mul_cancel (centralRealCartanChange s hs))).trans (Matrix.map_one _ (map_zero _) (map_one _))
  have hW : Commute m W := by
    have h := congrArg (fun Z : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦
      Z.map Complex.ofRealHom) (centralOrdinaryQuarterTurns_commute_frame hs x).eq
    have hreal : (Complex.ofRealHom : ℝ → ℂ) = algebraMap ℝ ℂ := by
      funext r
      rfl
    change m * W = W * m
    simpa only [m, W, Matrix.map_mul, hreal] using h
  have hW' : Commute m W' := commute_rightInverse hW hWW' hW'W
  have hL (i j : Fin n) (h : centralSplitAxis s hs i ≠ centralSplitAxis s hs j) :
      L i j = 0 := by
    have hz := congrArg p (centralOriginalOrdinaryCompact_axis_block_support s hs (.inl i) (.inl j)
      (by simpa only [centralRegularSplitSameBlock] using h))
    have heq := congrArg (fun Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ↦
      Y (.inl i) (.inl j)) hXE
    exact heq.symm.trans (hz.trans (map_zero p))
  have he (i j : Fin n) (h : centralSplitAxis s hs i = centralSplitAxis s hs j) :
      ε i = ε j := by
    simp only [centralSplitFunction_eq_of_axis_eq s hs x i j h]
  let c : Fin n → ℂ := fun i ↦ if ε i then 0 else 1
  let s₀ : Fin n → ℂ := fun i ↦ if ε i then 1 else 0
  have hX : Commute m X := by
    rw [hXblock]
    have hm : m = Matrix.fromBlocks (Matrix.diagonal c) (-Matrix.diagonal s₀)
        (Matrix.diagonal s₀) (Matrix.diagonal c) := by
      simp [m, c, s₀, splitFlagSignChangeMatrix, Matrix.fromBlocks_map, Matrix.diagonal_map, apply_ite]
    rw [hm]
    exact quarterTurnBlocks_commute (n := n) (s := s) (R := ℂ)
      (centralSplitAxis s hs) ε L he hL
  have hM : M₀ = W * X * W' := by
    dsimp only [X]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc W W', hWW', Matrix.one_mul, Matrix.mul_one]
  have hMK : Commute m M₀ := hM ▸ (hW.mul_right hX).mul_right hW'
  exact hMK

private def realRestrictionOfComplexPoint {R : Type} [CommRing R] [Algebra ℝ R]
    (b : (ℂ ⊗[ℝ] R) →ₐ[ℂ] ℂ) : R →ₐ[ℝ] ℂ :=
  (b.restrictScalars ℝ).comp Algebra.TensorProduct.includeRight

private theorem realRestrictionOfComplexPoint_matrix {R : Type} [CommRing R] [Algebra ℝ R]
    (b : (ℂ ⊗[ℝ] R) →ₐ[ℂ] ℂ) (Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Y.map (realRestrictionOfComplexPoint b) =
      (Y.map (Algebra.TensorProduct.includeRight : R →ₐ[ℝ] (ℂ ⊗[ℝ] R))).map b := rfl

private theorem centralQuarterTurn_matrix_ordinary (b : O →ₐ[ℂ] ℂ) :
    Commute ((M).map Complex.ofRealHom)
      ((compactComplexDefiningMatrix n).map (b.comp (rO).toAlgHom)) := by
  let p : centralOriginalOrdinaryCompactCoordinateAlgebra s hs →ₐ[ℝ] ℂ :=
    realRestrictionOfComplexPoint b
  have hbase : (centralOriginalOrdinaryGenericMatrix s hs).map p =
      (centralOriginalOrdinaryComplexGenericMatrix s hs).map b :=
    realRestrictionOfComplexPoint_matrix b (centralOriginalOrdinaryGenericMatrix s hs)
  have hrestriction := congrArg
    (fun Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O ↦ Y.map b)
    (centralOriginalOrdinaryComplexGenericMatrix_restriction s hs)
  have hcomp : ((compactComplexDefiningMatrix n).map (rO).toAlgHom).map b =
      (compactComplexDefiningMatrix n).map (b.comp (rO).toAlgHom) := by
    simp only [Matrix.map_map, AlgHom.coe_comp]
  exact (hbase.trans (hrestriction.trans hcomp)) ▸ (centralQuarterTurn_realPoint_commute hs x p)

/-- A blockwise quarter turn commutes with the whole ordinary compact
stabilizer, including every disconnected component. -/
theorem centralOrdinaryQuarterTurns_commutes_ordinary (b : O →ₐ[ℂ] ℂ) :
    Commute k (toConv (b.comp (rO).toAlgHom)) := by
  apply Commute.of_map (f := compactSymplecticDefiningPoints n)
    (compactSymplecticDefiningPoints_injective n)
  apply Subtype.ext
  apply Subtype.ext
  change (compactSymplecticDefiningPoints n k).val.val *
      (compactSymplecticDefiningPoints n (toConv (b.comp (rO).toAlgHom))).val.val =
    (compactSymplecticDefiningPoints n (toConv (b.comp (rO).toAlgHom))).val.val *
      (compactSymplecticDefiningPoints n k).val.val
  rw [compactSymplecticDefiningPoints_matrix n k,
    compactSymplecticDefiningPoints_matrix n (toConv (b.comp (rO).toAlgHom)),
    centralOrdinaryQuarterTurns_point_matrix]
  exact (centralQuarterTurn_matrix_ordinary hs x b).eq


/-- The ambient compact adjoint equivalence used for the normalization. -/
def centralOrdinaryQuarterTurns_lieEquiv : g ≃ₗ⁅ℂ⁆ g :=
  atPointLieEquiv (k).ofConv (P).pairCoordinates.adjoint (P).preservesBracket

theorem centralOrdinaryQuarterTurns_symm_apply (z : g) :
    (centralOrdinaryQuarterTurns_lieEquiv hs x).symm z =
      atPoint k⁻¹.ofConv (P).pairCoordinates.adjoint z := by
  let F := centralOrdinaryQuarterTurns_lieEquiv hs x
  have h : F (atPoint k⁻¹.ofConv (P).pairCoordinates.adjoint z) = z := by
    dsimp only [F, centralOrdinaryQuarterTurns_lieEquiv]
    rw [atPointLieEquiv_apply, ← atPoint_convMul, mul_inv_cancel, atPoint_convOne]
  exact F.injective ((F.apply_symm_apply z).trans h.symm)

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

/-- The derivative and the adjoint coaction of the actual ordinary
compact stabilizer are fixed under the same quarter turns. -/
theorem centralOrdinaryQuarterTurns_outer_compact
    {P₁ : PairCoordinates O g} (r : PairCoordinates.CompactRestriction (P).pairCoordinates P₁)
    (hr : r.coordinate = rO) :
    OrdinaryInduction.SRV.FixedInducingCompact
      («A» := ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) («B» := O) (h := g)
      r (centralOrdinaryQuarterTurns_lieEquiv hs x) := by
  have hO : AlgebraicPointsSeparate O := by
    intro a b h
    exact centralOrdinaryCompactRealPoints_separating s hs a b (fun q ↦ h (complexPoint _ q))
  exact cartanPoint_fixedInducingCompact
    (A₀ := (compactSymplecticCoordinateAlgebra n : Type))
    (g₀ := LieAlgebra.Symplectic.sp (Fin n) ℝ) (B := O) (P₁ := P₁) (P) r (centralOrdinaryQuarterTurns_lieEquiv hs x) k hO
    (fun z ↦ by simp only [centralOrdinaryQuarterTurns_lieEquiv, atPointLieEquiv_apply])
    (fun p ↦ by rw [hr]; exact centralOrdinaryQuarterTurns_commutes_ordinary hs x p)


set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual fine grading is fixed by the quarter-turn point. -/
theorem centralOrdinaryQuarterTurns_fixes_content (c : Fin n → ℝ) :
    centralOrdinaryQuarterTurns_lieEquiv hs x (originalNativeParameterElement n c) =
      originalNativeParameterElement n c := by
  have hcomm : Commute ((compactComplexDefiningMatrix n).map (k).ofConv)
      ((weightedRotation c).map (algebraMap ℝ ℂ)) := by
    rw [centralOrdinaryQuarterTurns_point_matrix]
    exact (centralOrdinaryQuarterTurns_commute_rotation hs x c).map
      (Complex.ofRealHom.mapMatrix)
  have h := (originalAdjoint_specialize_grading_fixed_iff n c (k).ofConv).mpr hcomm
  have h' := congrArg (TensorProduct.rid ℂ g) h
  change LinearMap.tensorComponent (k).ofConv.toLinearMap
    ((compactOriginalAdjoint n).coact (originalNativeParameterElement n c)) =
      (1 : ℂ) • originalNativeParameterElement n c at h'
  simpa only [centralOrdinaryQuarterTurns_lieEquiv, atPointLieEquiv_apply, atPoint, TauCeti.Comodule.coactComponent_apply, one_smul] using h'

section InnerCompact

variable {j b : ℕ} (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "Q" => originalContentParabolic n μ hμ (central_signedContent_ne_zero s hpos μ hlen hform)
local notation "I" => centralOriginalInductionGeometry s hs hpos μ hμ hlen hform
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (signedContent μ)
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs μ

/-- The lift of the quarter turn to the fine Levi commutes with the
full inner inducing compact subgroup. The compact square identifies
this commutation with the one already proved on the ordinary side. -/
theorem centralOrdinaryQuarterTurns_inner_point
    (J : OrdinaryInduction.SRV.InductionGeometry G O T)
    (hJ : (I).SameCompactRestrictions J) :
    ∃ k₁ : WithConv (B →ₐ[ℂ] ℂ),
      k₁.ofConv.comp (Q).restriction.toAlgHom = (k).ofConv ∧
      ∀ t : T →ₐ[ℂ] ℂ, Commute k₁
        (toConv (t.comp J.data.inner.parabolicData.compact.coordinate.toAlgHom)) := by
  obtain ⟨q, hq⟩ := centralOrdinaryQuarterTurns_lifts_fine hs x (signedContent μ)
  let k₁ := toConv q
  let f : WithConv (B →ₐ[ℂ] ℂ) →* WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₐ[ℂ] ℂ) :=
    BialgHom.mapDomain (Q).restriction
  have hf : f k₁ = k := congrArg toConv hq
  refine ⟨k₁, hq, fun t ↦ ?_⟩
  show k₁ * _ = _ * k₁
  have he : Function.Injective f := BialgHom.mapDomain_injective_of_surjective (Q).restriction (Q).restriction_surjective
  apply he
  rw [map_mul, map_mul, hf]
  have hcomp : f (toConv (t.comp J.data.inner.parabolicData.compact.coordinate.toAlgHom)) =
      toConv ((t.comp J.data.cartan.compact.coordinate.toAlgHom).comp (rO).toAlgHom) := by
    change toConv ((t.comp J.data.inner.parabolicData.compact.coordinate.toAlgHom).comp
      (Q).restriction.toAlgHom) = _
    rw [AlgHom.comp_assoc, ← BialgHom.comp_toAlgHom, J.compact_maps,
      BialgHom.comp_toAlgHom, ← AlgHom.comp_assoc]
    rw [hJ.2.2.1]
    rfl
  rw [hcomp]
  exact (centralOrdinaryQuarterTurns_commutes_ordinary hs x
    (t.comp J.data.cartan.compact.coordinate.toAlgHom)).eq

theorem centralOrdinaryQuarterTurns_commutes_ordinary_coordinate
    (J : OrdinaryInduction.SRV.InductionGeometry G O T)
    (hJ : (I).SameCompactRestrictions J) :
    Commute (toConv ((Algebra.ofId ℂ O).comp (k).ofConv))
      (toConv J.data.outer.parabolicData.compact.coordinate.toAlgHom) := by
  let r := J.data.outer.parabolicData.compact.coordinate.toAlgHom
  have hO : AlgebraicPointsSeparate O := by
    intro a b h
    exact centralOrdinaryCompactRealPoints_separating s hs a b (fun q ↦ h (complexPoint _ q))
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro a
  apply hO
  intro p
  change (p.comp ((toConv ((Algebra.ofId ℂ O).comp (k).ofConv) * toConv r).ofConv)) a =
    (p.comp ((toConv r * toConv ((Algebra.ofId ℂ O).comp (k).ofConv)).ofConv)) a
  rw [AlgHom.comp_convMul_distrib, AlgHom.comp_convMul_distrib, ← AlgHom.comp_assoc,
    Algebra.comp_ofId]
  change (k * toConv (p.comp r)).ofConv a = (toConv (p.comp r) * k).ofConv a
  rw [show r = (rO).toAlgHom from congrArg BialgHom.toAlgHom hJ.2.2.1]
  exact congrArg (fun q ↦ q.ofConv a) (centralOrdinaryQuarterTurns_commutes_ordinary hs x p).eq

theorem centralOrdinaryQuarterTurns_commutes_inner_coordinate
    (J : OrdinaryInduction.SRV.InductionGeometry G O T)
    (hJ : (I).SameCompactRestrictions J) (k₁ : WithConv (B →ₐ[ℂ] ℂ))
    (hk₁ : k₁.ofConv.comp (Q).restriction.toAlgHom = (k).ofConv) :
    Commute (toConv ((Algebra.ofId ℂ T).comp k₁.ofConv))
      (toConv J.data.inner.parabolicData.compact.coordinate.toAlgHom) := by
  have h := centralOrdinaryQuarterTurns_commutes_ordinary_coordinate hs x hpos μ hμ hlen hform J hJ
  have h' := congrArg (fun q ↦ J.data.cartan.compact.coordinate.toAlgHom.comp q.ofConv) h.eq
  rw [AlgHom.comp_convMul_distrib, AlgHom.comp_convMul_distrib, ← AlgHom.comp_assoc,
    Algebra.comp_ofId, ← BialgHom.comp_toAlgHom, ← J.compact_maps, BialgHom.comp_toAlgHom] at h'
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro a
  obtain ⟨a, rfl⟩ := (Q).restriction_surjective a
  have he :
      (toConv ((Algebra.ofId ℂ T).comp k₁.ofConv) *
        toConv J.data.inner.parabolicData.compact.coordinate.toAlgHom).ofConv.comp
          (Q).restriction.toAlgHom =
      (toConv J.data.inner.parabolicData.compact.coordinate.toAlgHom *
        toConv ((Algebra.ofId ℂ T).comp k₁.ofConv)).ofConv.comp
          (Q).restriction.toAlgHom := by
    rw [AlgHom.convMul_comp_bialgHom_distrib, AlgHom.convMul_comp_bialgHom_distrib]
    simpa only [AlgHom.comp_assoc, hk₁] using h'
  exact congrArg (fun f : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₐ[ℂ] T ↦ f a) he

end InnerCompact

end ClassicalFPP.SectionFour
