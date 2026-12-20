import ClassicalFPP.SectionFourTrivialIntermediateParabolic
import ClassicalFPP.PairCharacterPullbackSum

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "D" => Fin n ⊕ Fin n
local notation "swt" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

/-- Shift the determinant exponent on each specified positive moving axis. -/
def trivialLineStageCharacter (x : Fin n → ℝ) (E : Finset (Fin n)) (v : ℂ) :
    PairCharacter (lemma47SplitParabolicPair x) :=
  PairCharacter.finiteTrivialSum
    (fun i : E ↦ lemma47SplitDeterminantParameter x (x i) v) (fun _ ↦ rfl)

private theorem movingAxis_trace_of_singleton (x : Fin n → ℝ) (i : Fin n)
    (h : ∀ j : D, swt x j = swt x (.inl i) → j = .inl i)
    (X : lemma47OriginalSplitParabolicLie n x) :
    lemma47SplitFibreTrace x (x i) (lemma47OriginalSplitLeviProjection n x X) =
      (symplecticComplexification X.val).val (.inl i) (.inl i) := by
  let i₀ : lemma47SplitFibre x (x i) := ⟨.inl i, rfl⟩
  let _ : Unique (lemma47SplitFibre x (x i)) :=
    ⟨⟨i₀⟩, fun j ↦ Subtype.ext (h j.val j.property)⟩
  let Z : lemma47SplitParabolicMatrixLie (S := ℂ) x :=
    ⟨symplecticComplexification X.val, X.property⟩
  change (∑ j : lemma47SplitFibre x (x i),
    (symplecticComplexification ((lemma47OriginalSplitLeviProjection n x) X).val).val j.val j.val) = _
  rw [Fintype.sum_unique]
  change (symplecticComplexification
      ((symplecticComplexification (I := Fin n)).symm ((lemma47SplitLeviProjection x) Z).val)).val
        (.inl i) (.inl i) = _
  rw [LieEquiv.apply_symm_apply]
  change (if swt x (.inl i) = swt x (.inl i) then
      Z.val.val (.inl i) (.inl i) else 0) = _
  rw [if_pos rfl]

/-- On a stage where each moving line remains a separate signed
eigenspace, the shift is the sum of the corresponding diagonal entries. -/
theorem trivialLineStageCharacter_differential (x : Fin n → ℝ) (E : Finset (Fin n)) (v : ℂ)
    (h : ∀ i ∈ E, ∀ j : D, swt x j = swt x (.inl i) → j = .inl i)
    (X : lemma47OriginalSplitParabolicLie n x) :
    (trivialLineStageCharacter x E v).differential X = v * zeroMovingLineEvaluation E X.val := by
  change ((∑ i : E, (lemma47SplitDeterminantParameter x (x i) v).differential.toLinearMap) X) =
    v * zeroMovingLineEvaluation E X.val
  rw [LinearMap.sum_apply]
  simp only [LieHom.coe_toLinearMap, lemma47SplitDeterminantParameter_differential,
    fun i : E ↦ movingAxis_trace_of_singleton x i (h i i.property) X]
  rw [← Finset.mul_sum]
  congr 1
  exact Finset.sum_coe_sort E (fun i : Fin n ↦
    (symplecticComplexification X.val).val (.inl i) (.inl i))

/-- The original and intermediate parabolics carry the same moving
character, obtained from the larger parabolic. -/
theorem trivialLineStageCharacter_pullback (x : Fin n → ℝ) (E : Finset (Fin n)) (v : ℂ)
    (href : ∀ i j : D, swt (trivialLineMovingGrading E) i < swt (trivialLineMovingGrading E) j →
      swt x i < swt x j)
    (h : ∀ i ∈ E, ∀ j : D, swt x j = swt x (.inl i) → j = .inl i) :
    let y := trivialLineIntermediateSplit x E
    let p := lemma47OriginalSplitParabolicLie n (trivialLineMovingGrading E)
    let hx := (trivialLineIntermediate_parabolics_le_movingLie x E href).1
    let hy := (trivialLineIntermediate_parabolics_le_movingLie x E href).2
    (∀ X : lemma47OriginalSplitParabolicLie n x,
      (trivialLineStageCharacter x E v).differential X =
        (lemma47SplitDeterminantParameter (trivialLineMovingGrading E) 1 v).differential
          (show p from LieSubalgebra.inclusion hx X)) ∧
    (∀ X : lemma47OriginalSplitParabolicLie n y,
      (trivialLineStageCharacter y E v).differential X =
        (lemma47SplitDeterminantParameter (trivialLineMovingGrading E) 1 v).differential
          (show p from LieSubalgebra.inclusion hy X)) := by
  intro y p hx hy
  have h' (i : Fin n) (hi : i ∈ E) (j : D) (he : swt y j = swt y (.inl i)) : j = .inl i :=
    h i hi j ((trivialLineIntermediate_signed_eq x E href j (.inl i)).mp he)
  constructor
  · intro X
    rw [trivialLineStageCharacter_differential x E v h, trivialLineMovingDeterminant_differential]
    rfl
  · intro X
    rw [trivialLineStageCharacter_differential y E v h', trivialLineMovingDeterminant_differential]
    rfl

/-- Each moving positive line is a separate signed eigenspace in the prescribed enlarged flag. -/
theorem plateauTrivialLine_moving_axes_singleton {m R j b : ℕ}
    (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ k, 0 < d k)
    (he : Function.Injective d) (S : Finset (Fin b)) :
    let x := lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d
    ∀ i ∈ S.map (plateauTrivialLineAxis e), ∀ k : D, swt x k = swt x (.inl i) → k = .inl i := by
  intro x i hi k hk
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
  have ha : swt x (.inl (plateauTrivialLineAxis e a)) = d (.inr (.inr a)) := by
    change lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d (plateauTrivialLineAxis e a) = _
    simp [lemma47SplitAxis, plateauTrivialLineAxis]
  let z : lemma47SplitFibre x (d (.inr (.inr a))) := ⟨k, hk.trans ha⟩
  let F := lemma47PositiveSplitFibreEquiv (@lemma47SplitBlockAxes R j b) e d hd he (.inr (.inr a))
  obtain ⟨u, hu⟩ := F.surjective z
  have hu₀ : u = (0 : Fin 1) := Subsingleton.elim _ _
  subst u
  exact (congrArg Subtype.val hu).symm

/-- On both stages, the variation of the prescribed inducing parameter is
the restriction of one algebraic determinant character of the moving Levi. -/
theorem plateauTrivialLine_parameters_from_movingLevi {m R j b : ℕ}
    (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ k, 0 < d k)
    (he : Function.Injective d) (S : Finset (Fin b)) (t : Lemma47SplitBlock R j b → ℂ) (v : ℂ)
    (href : let E := S.map (plateauTrivialLineAxis e)
      let x := lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d
      ∀ i j : D, swt (trivialLineMovingGrading E) i < swt (trivialLineMovingGrading E) j →
        swt x i < swt x j) :
    let E := S.map (plateauTrivialLineAxis e)
    let x := lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d
    let y := trivialLineIntermediateSplit x E
    let hx := (trivialLineIntermediate_parabolics_le_movingLie x E href).1
    let hy := (trivialLineIntermediate_parabolics_le_movingLie x E href).2
    let π := lemma47OriginalSplitLeviProjection n (trivialLineMovingGrading E)
    let ζ := trivialLineMovingLeviCharacter E v
    (∀ X : lemma47OriginalSplitParabolicLie n x,
      (lemma47SplitDeterminantParameters x d (plateauTrivialLineParameters S t v)).differential X -
        (lemma47SplitDeterminantParameters x d t).differential X =
          ζ.differential (π (LieSubalgebra.inclusion hx X))) ∧
    (∀ X : lemma47OriginalSplitParabolicLie n y,
      (trivialLineStageCharacter y E v).differential X =
        ζ.differential (π (LieSubalgebra.inclusion hy X))) := by
  intro E x y hx hy π ζ
  refine ⟨plateauTrivialLine_differential_eq_movingLeviCharacter e d hd he S t v hx, ?_⟩
  intro X
  exact ((trivialLineStageCharacter_pullback x E v href
    (plateauTrivialLine_moving_axes_singleton e d hd he S)).2 X).trans
    (lemma47SplitDeterminantParameter_differential_of_levi _ _ _ (LieSubalgebra.inclusion hy X))

end ClassicalFPP.SectionFour






