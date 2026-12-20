import ClassicalFPP.SectionFourTrivialCentrality
import ClassicalFPP.SectionFourTrivialDirection
import ClassicalFPP.SectionFourTrivialMovingDeterminant
import ClassicalFPP.SectionFourLemma47SplitDeterminantParameter

/-! The moving-block Levi for the enlarged split flag. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n m R l b : ℕ}

local notation "J" => Lemma47SplitBlock R l b
local notation "I" => @lemma47SplitBlockAxes R l b

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R l b) ≃ Fin n)
  (d : Lemma47SplitBlock R l b → ℝ)
  (hd : ∀ i, 0 < d i) (he : Function.Injective d)

local notation "w" => @lemma47SplitAxis n (Fin m) J I e d

private def movingGradingPositiveFibreEquiv (E : Finset (Fin n)) :
    E ≃ lemma47SplitFibre (trivialLineMovingGrading E) 1 := by
  classical
  let f (i : E) : lemma47SplitFibre (trivialLineMovingGrading E) 1 :=
    ⟨.inl i.val, by
      change trivialLineMovingGrading E i.val = 1
      exact if_pos i.property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j h
    exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
  · rintro ⟨i | i, hi⟩
    · have hmem : i ∈ E := by
        by_contra hm
        change trivialLineMovingGrading E i = 1 at hi
        norm_num [trivialLineMovingGrading, hm] at hi
      exact ⟨⟨i, hmem⟩, rfl⟩
    · change -trivialLineMovingGrading E i = 1 at hi
      by_cases hm : i ∈ E <;> norm_num [trivialLineMovingGrading, hm] at hi

/-- The deformation character on the actual algebraic moving Levi. -/
def trivialLineMovingLeviCharacter (E : Finset (Fin n)) (v : ℂ) :
    PairCharacter (lemma47SplitLeviPair (trivialLineMovingGrading E)) :=
  lemma47SplitLeviDeterminantParameter (trivialLineMovingGrading E) 1 v

theorem trivialLineMovingLeviCharacter_differential (E : Finset (Fin n)) (v : ℂ)
    (X : trivialLineMovingLevi E) :
    (trivialLineMovingLeviCharacter E v).differential X =
      v * zeroMovingLineEvaluation E X.val := by
  rw [trivialLineMovingLeviCharacter, lemma47SplitLeviDeterminantParameter_differential]
  congr 1
  change (∑ i : lemma47SplitFibre (trivialLineMovingGrading E) 1,
      (symplecticComplexification X.val).val i.val i.val) =
    ∑ i ∈ E, (symplecticComplexification X.val).val (.inl i) (.inl i)
  rw [← (movingGradingPositiveFibreEquiv E).sum_comp]
  exact Finset.sum_coe_sort E (fun i : Fin n ↦
    (symplecticComplexification X.val).val (.inl i) (.inl i))

/-- The deformation character has zero differential on the derived
algebra of the actual intermediate Levi. -/
theorem trivialLineMovingLeviCharacter_zero_on_derived (E : Finset (Fin n)) (v : ℂ)
    (X : trivialLineMovingLevi E)
    (hX : X ∈ LieAlgebra.derivedSeries ℂ (trivialLineMovingLevi E) 1) :
    (trivialLineMovingLeviCharacter E v).differential X = 0 := by
  have hz : zeroMovingLineEvaluation E X.val = 0 :=
    trivialLineMovingEvaluation_zero_on_derived E X hX
  rw [trivialLineMovingLeviCharacter_differential, hz, mul_zero]

/-- The common shift of the moving lines is the continuous determinant
parameter of the positive moving space in the larger parabolic. -/
theorem trivialLineMovingDeterminant_differential (E : Finset (Fin n)) (v : ℂ)
    (X : lemma47OriginalSplitParabolicLie n (trivialLineMovingGrading E)) :
    (lemma47SplitDeterminantParameter (trivialLineMovingGrading E) 1 v).differential X =
      v * zeroMovingLineEvaluation E X.val := by
  rw [lemma47SplitDeterminantParameter_differential]
  congr 1
  let g := trivialLineMovingGrading E
  let Y : lemma47SplitParabolicMatrixLie (S := ℂ) g := ⟨symplecticComplexification X.val, X.property⟩
  have hdiag (i : Fin n ⊕ Fin n) :
      (symplecticComplexification ((lemma47OriginalSplitLeviProjection n g) X).val).val i i =
        (symplecticComplexification X.val).val i i := by
    change (symplecticComplexification
      (symplecticComplexification.symm ((lemma47SplitLeviProjection g) Y).val)).val i i = _
    rw [LieEquiv.apply_symm_apply]
    change (if OrdinaryInduction.splitDiagonalWeights (R := ℝ) g i =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) g i then Y.val.val i i else 0) = _
    exact if_pos rfl
  change (∑ i : lemma47SplitFibre g 1,
    (symplecticComplexification ((lemma47OriginalSplitLeviProjection n g) X).val).val i.val i.val) =
      ∑ i ∈ E, (symplecticComplexification X.val).val (.inl i) (.inl i)
  rw [← (movingGradingPositiveFibreEquiv E).sum_comp]
  simp only [hdiag]
  exact Finset.sum_coe_sort E
    (fun i : Fin n ↦ (symplecticComplexification X.val).val (.inl i) (.inl i))

include e d in
private theorem trivialLineAxis_splitWeight (a : Fin b) :
    w (plateauTrivialLineAxis e a) = d (.inr (.inr a)) := by
  change (Sum.elim (fun _ : Fin m ↦ (0 : ℝ)) (fun i : Sigma I ↦ d i.1))
    (e.symm (e (.inr ⟨.inr (.inr a), 0⟩))) = _
  rw [Equiv.symm_apply_apply]
  rfl

include e d hd he in
/-- The larger Levi for the moving trivial lines contains the Levi of
the enlarged split flag. Each moving trivial line is a full eigenspace
for the positive regular split element. -/
theorem plateauTrivialLine_levi_le (S : Finset (Fin b)) :
    lemma47OriginalSplitLeviLie n w ≤ trivialLineMovingLevi (S.map (plateauTrivialLineAxis e)) := by
  refine originalSplitLevi_le_trivialLineMovingLevi w _ ?_ ?_ ?_
  · intro x
    obtain ⟨i, rfl⟩ := e.surjective x
    rcases i with i | i
    · simp [lemma47SplitAxis]
    · simpa [lemma47SplitAxis] using (hd i.1).le
  · intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
    rw [trivialLineAxis_splitWeight]
    exact hd _
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    rw [trivialLineAxis_splitWeight] at hy
    obtain ⟨i, rfl⟩ := e.surjective y
    rcases i with i | ⟨j, i⟩
    · have hz : (0 : ℝ) = d (.inr (.inr a)) := by simpa [lemma47SplitAxis] using hy
      exact ((hd _).ne' hz.symm).elim
    · have hj : d j = d (.inr (.inr a)) := by simpa [lemma47SplitAxis] using hy
      have hj' : j = .inr (.inr a) := he hj
      subst j
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      exact Finset.mem_map_of_mem _ ha

/-- The direction used in the enlarged family vanishes on the derived
algebra of its larger moving-block Levi. -/
theorem plateauTrivialLine_direction_zero_on_derived (S : Finset (Fin b))
    (X : trivialLineMovingLevi (S.map (plateauTrivialLineAxis e)))
    (hX : X ∈ LieAlgebra.derivedSeries ℂ (trivialLineMovingLevi (S.map (plateauTrivialLineAxis e))) 1) :
    zeroMovingLineEvaluation (S.map (plateauTrivialLineAxis e)) X.val = 0 :=
  trivialLineMovingEvaluation_zero_on_derived _ X hX

include e d hd he in
/-- In a nested split flag the varying differential is the pullback of
the positive moving determinant character on the larger parabolic. -/
theorem plateauTrivialLine_differential_eq_moving_determinant (S : Finset (Fin b))
    (t : J → ℂ) (v : ℂ)
    (h : lemma47OriginalSplitParabolicLie n w ≤ lemma47OriginalSplitParabolicLie n
      (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))))
    (X : lemma47OriginalSplitParabolicLie n w) :
    (lemma47SplitDeterminantParameters (n := n) w d (plateauTrivialLineParameters S t v)).differential X -
      (lemma47SplitDeterminantParameters (n := n) w d t).differential X =
        (lemma47SplitDeterminantParameter (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e)))
          1 v).differential (LieSubalgebra.inclusion h X) := by
  rw [plateauTrivialLine_differential e d hd he, trivialLineMovingDeterminant_differential]
  rfl

include e d hd he in
/-- The differential of the real moving determinant twist agrees with
the change of the normalized algebraic inducing parameter on every
real tangent vector of the finer flag. -/
theorem plateauTrivialLine_differential_of_real_curve (S : Finset (Fin b))
    (t : J → ℂ) (v : ℂ) (X : LieAlgebra.Symplectic.sp (Fin n) ℝ)
    (hX : (1 : ℂ) ⊗ₜ[ℝ] X ∈ lemma47OriginalSplitParabolicLie n w)
    (g : ℝ → symplecticSplitFlagParabolic (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))))
    (hg : g 0 = 1) (hcurve : HasDerivAt (fun x ↦ (g x).val.val) X.val 0) :
    let Y : lemma47OriginalSplitParabolicLie n w := ⟨(1 : ℂ) ⊗ₜ[ℝ] X, hX⟩
    HasDerivAt (fun x ↦ (originalMovingDeterminantTwist (S.map (plateauTrivialLineAxis e)) v (g x) : ℂ))
      ((lemma47SplitDeterminantParameters (n := n) w d (plateauTrivialLineParameters S t v)).differential Y -
        (lemma47SplitDeterminantParameters (n := n) w d t).differential Y) 0 := by
  intro Y
  rw [plateauTrivialLine_differential e d hd he]
  let E := S.map (plateauTrivialLineAxis e)
  have htrace : zeroMovingLineEvaluation E Y.val = ↑(∑ i ∈ E, X.val (.inl i) (.inl i)) := by
    change (∑ i ∈ E, (symplecticComplexification ((1 : ℂ) ⊗ₜ[ℝ] X)).val (.inl i) (.inl i)) = _
    rw [symplecticComplexification_tmul, one_smul, Complex.ofReal_sum]
    rfl
  change HasDerivAt _ (v * zeroMovingLineEvaluation E Y.val) 0
  rw [htrace]
  exact originalMovingDeterminantTwist_hasDerivAt E v g hg X.val hcurve

include e d hd he in
/-- At the actual fine flag the moving parameter is obtained by
restricting the character of the intermediate Levi along the original
parabolic inclusion and Levi projection. -/
theorem plateauTrivialLine_differential_eq_movingLeviCharacter (S : Finset (Fin b))
    (t : J → ℂ) (v : ℂ)
    (h : lemma47OriginalSplitParabolicLie n w ≤ lemma47OriginalSplitParabolicLie n
      (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))))
    (X : lemma47OriginalSplitParabolicLie n w) :
    let E := S.map (plateauTrivialLineAxis e)
    (lemma47SplitDeterminantParameters (n := n) w d
      (plateauTrivialLineParameters S t v)).differential X -
      (lemma47SplitDeterminantParameters (n := n) w d t).differential X =
      (trivialLineMovingLeviCharacter E v).differential
        (lemma47OriginalSplitLeviProjection n (trivialLineMovingGrading E)
          (LieSubalgebra.inclusion h X)) := by
  intro E
  rw [plateauTrivialLine_differential_eq_moving_determinant e d hd he S t v h,
    lemma47SplitDeterminantParameter_differential_of_levi]
  rfl

end ClassicalFPP.SectionFour
