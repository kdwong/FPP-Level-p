import ClassicalFPP.SectionFourTrivialExchangeLieBlock
import ClassicalFPP.SectionFourTrivialRelativeWallPair
import ClassicalFPP.SectionFourTrivialTwoLineEvaluationTransfer
import ClassicalFPP.SectionFourLemma47SplitDeterminantParameter
import ClassicalFPP.SectionFourTrivialTwoLineInducingAction
import ClassicalFPP.SectionFourTrivialAlgebraicPositiveGradeSwap
import ClassicalFPP.SectionFourLemma47CompactKernel

/-! The rank-one differential on the original normalized wall module. -/

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped Matrix TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

open RealPlane
attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  (e : Fin 2 ⊕ I ≃ Fin n) (ε : Fin n → Bool) (x y : Fin n → ℝ)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "Ax" => Fin n ⊕ Fin n
local notation "σ" => exchangeSignedAxes ε
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "a" => e (Sum.inl (0 : Fin 2))
local notation "b" => e (Sum.inl (1 : Fin 2))
local notation:max "p" x:arg => lemma47OriginalSplitParabolicLie n x
local notation:max "l" x:arg => lemma47OriginalSplitLeviLie n x
local notation:max "C" x:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x)
local notation:max "r" x:arg => lemma47SplitCompactComplexRestriction x
local notation:max "L" x:arg => lemma47SplitLeviPair x
local notation "D" => ((p x).comap (l y).incl)
local notation "J" => signedExchangeSymplecticLieBlock e ε

variable (hc : OrdinaryInduction.splitDiagonalWeights (R := ℝ) y
    (exchangeSignedAxes ε (.inl (e (.inl (0 : Fin 2))))) =
  OrdinaryInduction.splitDiagonalWeights (R := ℝ) y
    (exchangeSignedAxes ε (.inl (e (.inl (1 : Fin 2))))))

include e ε hc in
/-- The traceless rank-one algebra of the two signed axes is a Lie
subalgebra of the actual wall Levi. -/
def lemma47TwoLineWallLie : planeLie →ₗ⁅ℂ⁆ l y where
  toLinearMap := ((J).comp planeLie.incl).toLinearMap.codRestrict (l y).toSubmodule (fun V ↦
    signedExchangeSymplecticLieBlock_mem_levi e ε y (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> first | rfl | exact hc | exact hc.symm) V.val)
  map_lie' := fun {Y Z} ↦ Subtype.ext (((J).comp planeLie.incl).map_lie Y Z)

/-- The compact Cartan element of the active two-line algebra is a
tangent vector of the compact group of the actual coarse flag. -/
theorem exists_lemma47TwoLineWall_compactCartan :
    ∃ tangent : AlgebraicGroupLieAlgebra ℂ (C y), (L y).inclusion tangent = (lemma47TwoLineWallLie e ε y hc) planeH := by
  let W := exchangeBlockMatrix e planeH.val
  have hW (i k : Fin n) : W k i = -W i k := by
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨k, rfl⟩ := e.surjective k
    rcases i with i | i <;> rcases k with k | k
    · fin_cases i <;> fin_cases k <;> simp [W, exchangeBlockMatrix, planeH]
    all_goals simp [W, exchangeBlockMatrix]
  let Y := (lemma47TwoLineWallLie e ε y hc) planeH
  let A := symplecticComplexification (I := Fin n)
  have hskew : -(A Y.val).val.transpose = (A Y.val).val := by
    ext i k
    obtain ⟨i, rfl⟩ := (σ).surjective i
    obtain ⟨k, rfl⟩ := (σ).surjective k
    change -(A (J planeH.val)).val (σ k) (σ i) = (A (J planeH.val)).val (σ i) (σ k)
    rw [signedExchangeSymplecticLieBlock_entry, signedExchangeSymplecticLieBlock_entry,
      mul_comm (exchangeAxisSign ε k) (exchangeAxisSign ε i)]
    rcases i with i | i <;> rcases k with k | k
    · change -(_ * W k i) = _ * W i k
      rw [hW i k, mul_neg, neg_neg]
    · simp [symplecticLeviMatrix]
    · simp [symplecticLeviMatrix]
    · change -(_ * -W i k) = _ * -W k i
      rw [hW i k, mul_neg, neg_neg, neg_neg]
  obtain ⟨tangent, hD⟩ := (compactDefiningSymplecticLieHom_mem_range_iff n (A Y.val)).mpr hskew
  have hY : Y.val ∈ (lemma47SplitAmbientPair y).inclusion.range := by
    rw [lemma47SplitCompactTangent_range]
    refine ⟨⟨tangent, A.injective ?_⟩, lemma47OriginalSplitLevi_le_parabolic n y Y.property⟩
    change A (A.symm (compactDefiningSymplecticLieHom n tangent)) = A Y.val
    exact (A.apply_symm_apply _).trans hD
  obtain ⟨T, hT⟩ := hY
  exact ⟨T, Subtype.ext hT⟩

/-- The compact tangent acts by the two-line rotation in the original
native compact coordinates, conjugated by the signed diagonal phases. -/
theorem lemma47TwoLineWall_compactCartan_matrix
    (D₀ : AlgebraicGroupLieAlgebra ℂ (C y)) (hD₀ : (L y).inclusion D₀ = (lemma47TwoLineWallLie e ε y hc) planeH) :
    let z := Matrix.diagonal (fun i : Fin n ↦ if ε i then Complex.I else 1)
    let z' := Matrix.diagonal (fun i : Fin n ↦ if ε i then -Complex.I else 1)
    originalNativeCompactLieEquiv n
      ((originalCompactTangentEquiv n).symm (coordinateTangentMap (r y) D₀)) =
      z * (Complex.I • (Matrix.single b a 1 - Matrix.single a b 1)) * z' := by
  intro z z'
  let X := (originalCompactTangentEquiv n).symm (coordinateTangentMap (r y) D₀)
  have hX : X.val = (lemma47TwoLineWallLie e ε y hc planeH).val :=
    (originalCompactTangentEquiv_inclusion n X).symm.trans <|
      (congrArg (fun T ↦ (originalSymplecticCartanPair n).inclusion T)
        ((originalCompactTangentEquiv n).apply_symm_apply (coordinateTangentMap (r y) D₀))).trans
        (congrArg Subtype.val hD₀)
  have hY : -planeH.val.transpose = planeH.val := by
    ext i column
    fin_cases i <;> fin_cases column <;> simp [planeH]
  have h := originalNativeCompactLieEquiv_coordinates n X
  rw [hX] at h
  change (originalNativeSymplecticMatrixCoordinates n).lie (J planeH.val) = _ at h
  have hm := h.symm.trans (signedExchangeSymplecticLieBlock_native_skew e ε planeH.val hY)
  have hm' := congrArg (fun M : LieAlgebra.Symplectic.sp (Fin n) ℂ ↦ M.val.toBlocks₁₁) hm
  have hM : exchangeBlockMatrix e planeH.val =
      Complex.I • (Matrix.single b a 1 - Matrix.single a b 1) := by
    ext i column
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨column, rfl⟩ := e.surjective column
    rcases i with i | i <;> rcases column with column | column
    · fin_cases i <;> fin_cases column <;>
        simp [exchangeBlockMatrix, planeH, Matrix.single_apply, e.apply_eq_iff_eq]
    all_goals simp [exchangeBlockMatrix, Matrix.single_apply, e.apply_eq_iff_eq]
  change originalNativeCompactLieEquiv n X = z * exchangeBlockMatrix e planeH.val * z' at hm'
  rw [hM] at hm'
  exact hm'

/-- For strictly ordered fine grades the original wall parabolic
contains the upper triangular subalgebra of the two signed axes. -/
theorem lemma47TwoLineWallLie_upper (hx : w x (σ (.inl b)) < w x (σ (.inl a)))
    (Y : planeLie) (hY : Y.val 1 0 = 0) : (lemma47TwoLineWallLie e ε y hc) Y ∈ D := by
  change J Y.val ∈ p x
  apply signedExchangeSymplecticLieBlock_mem_parabolic e ε x Y.val
  intro i column hij
  fin_cases i <;> fin_cases column
  · exact (lt_irrefl _ hij).elim
  · exact (not_lt_of_ge hx.le hij).elim
  · exact hY
  · exact (lt_irrefl _ hij).elim

variable (φ : (C y) →ₐc[ℂ] (C x)) (hφ : φ.comp (r y) = r x) (hBx : AlgebraicPointsSeparate (C x))
  (hxy : ∀ i j : Fin n ⊕ Fin n, w y i < w y j → w x i < w x j)

local notation "N" => lemma47SplitWallNormalizedData x y φ hφ hBx hxy

/-- The half-density character on the original rank-one wall is the
split diagonal coordinate in the traceless two-line block. -/
theorem lemma47TwoLineWall_halfDensity
    (hwall : ∀ i j : Ax, (w x (σ j) < w x (σ i) ∧ w y (σ i) = w y (σ j)) ↔
      (i = .inl a ∧ j = .inl b) ∨ (i = .inr b ∧ j = .inr a))
    (Y : planeLie) (hY : Y.val 1 0 = 0) (h : (lemma47TwoLineWallLie e ε y hc) Y ∈ D) :
    (N).halfDensity.differential ⟨(lemma47TwoLineWallLie e ε y hc) Y, h⟩ = Y.val 0 0 := by
  let X : D := ⟨(lemma47TwoLineWallLie e ε y hc) Y, h⟩
  rw [(N).halfTrace]
  change (1 / 2 : ℂ) * LinearMap.trace ℂ (lemma47SplitWallRelativeData x y φ hφ hBx).radical.V
    ((lemma47SplitWallRelativeData x y φ hφ hBx).radical.action X) = Y.val 0 0
  rw [splitWallRelativeRadical_trace x y φ hφ hBx X]
  exact signedTwoLineRelativeRadical_halfTrace ε e x y hwall Y hY
    ⟨X.val.val, X.property, X.val.property⟩ rfl

section Determinant

open scoped BigOperators

local notation "A" => symplecticComplexification (I := Fin n)

private theorem lemma47TwoLineSignedDiagonal (Y : planeLie) (i : Ax) :
    (A (J Y.val)).val (σ i) (σ i) =
      (if i = .inl a then Y.val 0 0 else 0) + (if i = .inl b then Y.val 1 1 else 0) -
        (if i = .inr a then Y.val 0 0 else 0) - (if i = .inr b then Y.val 1 1 else 0) := by
  have hd (k : Fin n) : exchangeBlockMatrix e Y.val k k =
      (if k = a then Y.val 0 0 else 0) + (if k = b then Y.val 1 1 else 0) := by
    obtain ⟨k, rfl⟩ := e.surjective k
    rcases k with k | k
    · fin_cases k <;> simp [exchangeBlockMatrix]
    · simp [exchangeBlockMatrix]
  rw [signedExchangeSymplecticLieBlock_entry]
  have h (i : Ax) : exchangeAxisSign ε i * exchangeAxisSign ε i = 1 := exchangeAxisSign_sq ε i
  rw [h i, one_mul]
  rcases i with i | i
  · simpa [symplecticLeviMatrix] using hd i
  · change -exchangeBlockMatrix e Y.val i i = _
    rw [hd]
    simp [neg_add, sub_eq_add_neg, add_comm]

/-- The determinant differential on any specified positive fibre is
its share of the two signed diagonal entries. -/
theorem lemma47TwoLineWall_fibreTrace
    (hpos₀ : 0 < w x (σ (.inl a))) (hpos₁ : 0 < w x (σ (.inl b))) (c : ℝ) (hc₀ : 0 < c)
    (Y : planeLie) (hY : (lemma47TwoLineWallLie e ε y hc) Y ∈ D) :
    lemma47SplitFibreTrace x c ((lemma47OriginalSplitLeviProjection n x)
      (lemma47SplitWallParabolicInclusion x y ⟨(lemma47TwoLineWallLie e ε y hc) Y, hY⟩)) =
      (if w x (σ (.inl a)) = c then Y.val 0 0 else 0) +
        (if w x (σ (.inl b)) = c then Y.val 1 1 else 0) := by
  classical
  let V : p x := lemma47SplitWallParabolicInclusion x y ⟨(lemma47TwoLineWallLie e ε y hc) Y, hY⟩
  change (∑ i : lemma47SplitFibre x c, (A ((lemma47OriginalSplitLeviProjection n x) V).val).val
    i.val i.val) = _
  simp only [lemma47OriginalSplitLeviProjection_entry, if_pos rfl, if_true]
  let fibre : Ax → Prop := fun k ↦ w x k = c
  let diagonal : Ax → ℂ := fun k ↦ (A (J Y.val)).val k k
  let indices := Finset.univ.filter fibre
  have hindices (k : Ax) : k ∈ indices ↔ fibre k := by simp [indices]
  have hsum : (∑ k : {k : Ax // fibre k}, diagonal k.val) =
      ∑ k : Ax, if fibre k then diagonal k else 0 := by
    calc
      _ = ∑ k ∈ indices, diagonal k := (Finset.sum_subtype indices hindices diagonal).symm
      _ = _ := by simp only [indices, Finset.sum_filter]
  change (∑ k : {k : Ax // fibre k}, diagonal k.val) = _
  rw [hsum]
  change (∑ k : Ax, if w x k = c then (A (J Y.val)).val k k else 0) = _
  rw [← (σ).sum_comp (fun k : Ax ↦ if w x k = c then (A (J Y.val)).val k k else 0)]
  simp only [lemma47TwoLineSignedDiagonal e ε]
  have hneg (i : Fin n) : w x (σ (.inr i)) = -w x (σ (.inl i)) := by
    cases hi : ε i <;> simp [exchangeSignedAxes, OrdinaryInduction.splitDiagonalWeights, hi]
  have ha : w x (σ (.inr a)) ≠ c := by rw [hneg]; linarith
  have hb : w x (σ (.inr b)) ≠ c := by rw [hneg]; linarith
  rw [show (fun i : Ax ↦ if w x (σ i) = c then
      (if i = .inl a then Y.val 0 0 else 0) + (if i = .inl b then Y.val 1 1 else 0) -
      (if i = .inr a then Y.val 0 0 else 0) - (if i = .inr b then Y.val 1 1 else 0) else 0) =
    fun i ↦ (if i = .inl a then (if w x (σ (.inl a)) = c then Y.val 0 0 else 0) else 0) +
      (if i = .inl b then (if w x (σ (.inl b)) = c then Y.val 1 1 else 0) else 0) from by
    funext i
    rcases i with i | i
    · by_cases hi : i = a
      · subst i; simp [Sum.inl.injEq]
      · by_cases hi' : i = b
        · subst i; simp [hi, Ne.symm hi]
        · simp [hi, hi']
    · by_cases hi : i = a
      · subst i; simp [ha]
      · by_cases hi' : i = b
        · subst i; simp [hb]
        · simp [hi, hi']]
  simp [Finset.sum_add_distrib]

/-- The exchange parameter is the difference of the determinant
parameters on the two positive signed fibres. -/
theorem lemma47TwoLineWall_parameterDifferential
    {J₀ : Type} [Fintype J₀] (c : J₀ → ℝ) (hcpos : ∀ k, 0 < c k) (t : J₀ → ℂ)
    (hpos₀ : 0 < w x (σ (.inl a))) (hpos₁ : 0 < w x (σ (.inl b)))
    (Y : planeLie) (hY : (lemma47TwoLineWallLie e ε y hc) Y ∈ D) :
    (lemma47SplitDeterminantParameters x c t).differential
      (lemma47SplitWallParabolicInclusion x y ⟨(lemma47TwoLineWallLie e ε y hc) Y, hY⟩) =
      ((∑ k, if w x (σ (.inl a)) = c k then t k else 0) -
        (∑ k, if w x (σ (.inl b)) = c k then t k else 0)) * Y.val 0 0 := by
  classical
  have ht := Y.property
  change Y.val.trace = 0 at ht
  rw [Matrix.trace, Fin.sum_univ_two] at ht
  have hd : Y.val 1 1 = -Y.val 0 0 := by
    change Y.val 0 0 + Y.val 1 1 = 0 at ht
    linear_combination ht
  rw [lemma47SplitDeterminantParameters_differential]
  simp only [lemma47TwoLineWall_fibreTrace e ε x y hc hpos₀ hpos₁ _ (hcpos _) Y hY, hd]
  simp only [mul_add, mul_ite, mul_zero, mul_neg, ite_neg, ← Finset.sum_mul,
    Finset.sum_add_distrib, sub_eq_add_neg]
  have ha' (k : J₀) :
      (if w x (σ (.inl a)) = c k then t k * Y.val 0 0 else 0) =
        (if w x (σ (.inl a)) = c k then t k else 0) * Y.val 0 0 := by
    split_ifs <;> simp
  have hb' (k : J₀) :
      (if w x (σ (.inl b)) = c k then -(t k * Y.val 0 0) else 0) =
        -((if w x (σ (.inl b)) = c k then t k else 0) * Y.val 0 0) := by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun k _ ↦ ha' k), Finset.sum_congr rfl (fun k _ ↦ hb' k),
    Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.sum_mul, add_mul, neg_mul]

/-- Normalized evaluation on the original two-line wall has its
rank-one triangular differential, with the full inducing coefficient
retained. The only condition on that coefficient is that its two active
line factors have zero Lie action. -/
theorem lemma47TwoLineWall_normalizedEvaluation
    (hwall : ∀ i j : Ax, (w x (σ j) < w x (σ i) ∧ w y (σ i) = w y (σ j)) ↔
      (i = .inl a ∧ j = .inl b) ∨ (i = .inr b ∧ j = .inr a))
    (hx : w x (σ (.inl b)) < w x (σ (.inl a)))
    {J₀ : Type} [Fintype J₀] (c : J₀ → ℝ) (hcpos : ∀ k, 0 < c k) (t : J₀ → ℂ)
    (hpos₀ : 0 < w x (σ (.inl a))) (hpos₁ : 0 < w x (σ (.inl b)))
    (Z : Representations (L x))
    (hZ : ∀ (Y : planeLie) (hY : Y.val 1 0 = 0) z,
      Z.action ((N).parabolicData.projection ⟨(lemma47TwoLineWallLie e ε y hc) Y, lemma47TwoLineWallLie_upper e ε x y hc hx Y hY⟩) z = 0) :
    let hL := lemma47SplitWallLevi_preservesBracket y
    let ψ := (lemma47SplitDeterminantParameters x c t).pullbackAlong
      (lemma47SplitWallParabolicInclusion x y) (lemma47SplitWallParabolicInclusion_tangent x y φ hφ hBx)
      (lemma47SplitWallParabolicInclusion_adjoint x y φ hφ hBx)
    let V := ((N).parameterFunctor ψ hL).obj Z
    let ev := (N).parameterEvaluation hL ψ Z
    let u := (∑ k, if w x (σ (.inl a)) = c k then t k else 0) -
      (∑ k, if w x (σ (.inl b)) = c k then t k else 0)
    ∀ (Y : planeLie), Y.val 1 0 = 0 →
      ev.comp ((V.action.comp (lemma47TwoLineWallLie e ε y hc)) Y) = ((u + 1) * Y.val 0 0) • ev := by
  intro hL ψ V ev u
  apply twoLine_normalizedEvaluation_of_parabolic N hL ψ Z (lemma47TwoLineWallLie e ε y hc) u
    (lemma47TwoLineWallLie_upper e ε x y hc hx) hZ
  intro Y hY
  let h := lemma47TwoLineWallLie_upper e ε x y hc hx Y hY
  rw [lemma47TwoLineWall_halfDensity e ε x y hc φ hφ hBx hxy hwall Y hY h]
  change Y.val 0 0 + (lemma47SplitDeterminantParameters x c t).differential
    (lemma47SplitWallParabolicInclusion x y ⟨(lemma47TwoLineWallLie e ε y hc) Y, h⟩) = _
  rw [lemma47TwoLineWall_parameterDifferential e ε x y hc c hcpos t hpos₀ hpos₁ Y h]
  change Y.val 0 0 + u * Y.val 0 0 = (u + 1) * Y.val 0 0
  ring

/-- Projection to a fine split eigenspace outside the active signed
axes annihilates the rank-one wall block. -/
theorem lemma47TwoLineWall_fibreLieHom_eq_zero
    (c : ℝ) (hcAct : ∀ i : Fin 2,
      w x (σ (.inl (e (.inl i)))) ≠ c ∧ w x (σ (.inr (e (.inl i)))) ≠ c)
    (Y : planeLie) (hY : (lemma47TwoLineWallLie e ε y hc) Y ∈ D) :
    lemma47SplitFibreLieHom x c ((lemma47OriginalSplitLeviProjection n x)
      (lemma47SplitWallParabolicInclusion x y ⟨(lemma47TwoLineWallLie e ε y hc) Y, hY⟩)) = 0 := by
  let V : p x := lemma47SplitWallParabolicInclusion x y ⟨(lemma47TwoLineWallLie e ε y hc) Y, hY⟩
  ext i j₀
  change (A ((lemma47OriginalSplitLeviProjection n x) V).val).val i.val j₀.val = 0
  rw [lemma47OriginalSplitLeviProjection_entry, if_pos (i.property.trans j₀.property.symm)]
  obtain ⟨i₁, hi₁⟩ := (σ).surjective i.val
  obtain ⟨j₁, hj₁⟩ := (σ).surjective j₀.val
  change (A (J Y.val)).val i.val j₀.val = 0
  rw [← hi₁, ← hj₁, signedExchangeSymplecticLieBlock_entry]
  have hi : w x (σ i₁) = c := hi₁ ▸ i.property
  have hj : w x (σ j₁) = c := hj₁ ▸ j₀.property
  suffices hz : (symplecticLeviMatrix (exchangeBlockMatrix e Y.val)) i₁ j₁ = 0 by rw [hz, mul_zero]
  rcases i₁ with i₁ | i₁ <;> rcases j₁ with j₁ | j₁
  · by_contra hne
    obtain ⟨k, _, hk, _, _⟩ := exchangeBlockMatrix_nonzero e Y.val i₁ j₁ hne
    exact (hcAct k).1 (hk ▸ hi)
  · rfl
  · rfl
  · by_contra hne
    have hz : exchangeBlockMatrix e Y.val j₁ i₁ ≠ 0 := fun h ↦ hne (by
      change -exchangeBlockMatrix e Y.val j₁ i₁ = 0
      rw [h, neg_zero])
    obtain ⟨k, _, hk, _, _⟩ := exchangeBlockMatrix_nonzero e Y.val j₁ i₁ hz
    exact (hcAct k).2 (hk ▸ hj)


end Determinant
/-- A wall merging adjacent signed singleton grades has exactly the
support of the corresponding short root in the relative radical. -/
theorem exists_lemma47TwoLineWall_grading
    (hpos : 0 < w x (σ (.inl b))) (hlt : w x (σ (.inl b)) < w x (σ (.inl a)))
    (hadj : ∀ i : Ax, w x (σ (.inl b)) ≤ w x i → w x i ≤ w x (σ (.inl a)) →
      i = σ (.inl b) ∨ i = σ (.inl a)) :
    ∃ x' y' : Fin n → ℝ,
      w y' (σ (.inl a)) = w y' (σ (.inl b)) ∧
      (∀ i j : Ax, w y' i < w y' j → w x i < w x j ∧ w x' i < w x' j) ∧
      (∀ i j : Ax, w x' i = w x' j ↔ w x i = w x j) ∧
      ∀ i j : Ax, (w x (σ j) < w x (σ i) ∧ w y' (σ i) = w y' (σ j)) ↔
        (i = .inl a ∧ j = .inl b) ∨ (i = .inr b ∧ j = .inr a) := by
  let u := w x (σ (.inl b))
  let v := w x (σ (.inl a))
  have hgap (i : Ax) (hi : u ≤ w x i) (hj : w x i ≤ v) : w x i = u ∨ w x i = v := by
    rcases hadj i hi hj with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨x', y', ht, hm, heq, _, hlost⟩ := exists_algebraic_adjacentPositiveGradeSwap x hpos hlt hgap
  refine ⟨x', y', (ht _ (Or.inr rfl)).trans (ht _ (Or.inl rfl)).symm, hm, heq, ?_⟩
  let opp : Ax → Ax := Sum.elim Sum.inr Sum.inl
  have hneg (z : Ax) : w x (σ (opp z)) = -w x (σ z) := by
    rcases z with z | z <;> cases h : ε z <;>
      simp [exchangeSignedAxes, OrdinaryInduction.splitDiagonalWeights, opp, h]
  have hinv (z : Ax) : opp (opp z) = z := by cases z <;> rfl
  have hu (z : Ax) : w x (σ z) = u ↔ z = .inl b := by
    constructor
    · intro hz
      rcases hadj (σ z) hz.ge (hz.trans_le hlt.le) with h | h
      · exact (σ).injective h
      · exact (hlt.ne (h ▸ hz).symm).elim
    · intro h; subst z; rfl
  have hv (z : Ax) : w x (σ z) = v ↔ z = .inl a := by
    constructor
    · intro hz
      rcases hadj (σ z) (hz.symm ▸ hlt.le) hz.le with h | h
      · exact (hlt.ne (h ▸ hz)).elim
      · exact (σ).injective h
    · intro h; subst z; rfl
  have hn (z z₀ : Ax) : opp z = z₀ ↔ z = opp z₀ := by
    constructor <;> intro h
    · rw [← h, hinv]
    · rw [h, hinv]
  have hov (z : Ax) : w x (σ z) = -v ↔ z = .inr a := by
    rw [← neg_eq_iff_eq_neg, ← hneg z, hv, hn]
    rfl
  have hou (z : Ax) : w x (σ z) = -u ↔ z = .inr b := by
    rw [← neg_eq_iff_eq_neg, ← hneg z, hu, hn]
    rfl
  intro i column
  rw [eq_comm («a» := w y' (σ i)), hlost, hu, hv, hov, hou]
  tauto

end ClassicalFPP.SectionFour
