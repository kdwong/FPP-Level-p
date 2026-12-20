import ClassicalFPP.SplitAxisMultiplicities
import ClassicalFPP.SectionFourLemma47SplitPointSeparation
import ClassicalFPP.SectionFourOrdinaryCompactChangeOfBasis

/-! Separation by real points of the compact stabilizer in the diagonal
coordinates of the regular central split element. -/

noncomputable section

open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

local notation "J" => Lemma47SplitBlock s (n - 2 * s) 0
local notation "I" => @lemma47SplitBlockAxes s (n - 2 * s) 0

private def splitBlockIndex : J ≃ Fin (n - s) :=
  (Equiv.sumCongr (Equiv.refl (Fin s)) (Equiv.sumEmpty (Fin (n - 2 * s)) (Fin 0))).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

private def splitBlockFiber (j : J) :
    I j ≃ {i : Fin n // centralSplitAxis s hs i = splitBlockIndex s hs j} := by
  apply Fintype.equivOfCardEq
  rw [centralSplitAxis_fiber_card]
  rcases j with i | (i | i)
  · have h : (splitBlockIndex s hs (.inl i)).val < s := i.isLt
    simp [lemma47SplitBlockAxes, h]
  · have h : ¬ (splitBlockIndex s hs (.inr (.inl i))).val < s := by
      change ¬ s + i.val < s
      omega
    simp [lemma47SplitBlockAxes, h]
  · exact Fin.elim0 i

private def splitBlockAxes : Fin 0 ⊕ Sigma I ≃ Fin n :=
  (Equiv.emptySum (Fin 0) (Sigma I)).trans
    ((Equiv.sigmaCongr (splitBlockIndex s hs) (splitBlockFiber s hs)).trans
      (Equiv.sigmaFiberEquiv (centralSplitAxis s hs)))

private def splitBlockParameter (j : J) : ℝ :=
  ((n - s : ℕ) : ℝ) - ((splitBlockIndex s hs j).val : ℝ)

private theorem splitBlockParameter_pos (j : J) : 0 < splitBlockParameter s hs j := by
  unfold splitBlockParameter
  exact sub_pos.mpr (by exact_mod_cast (splitBlockIndex s hs j).isLt)

private theorem splitBlockParameter_injective : Function.Injective (splitBlockParameter s hs) := by
  intro i j h
  apply (splitBlockIndex s hs).injective
  apply Fin.ext
  have he : ((splitBlockIndex s hs i).val : ℝ) = ((splitBlockIndex s hs j).val : ℝ) := by
    dsimp [splitBlockParameter] at h
    linarith
  exact_mod_cast he

private theorem splitBlockAxis_eq :
    lemma47SplitAxis I (splitBlockAxes s hs) (splitBlockParameter s hs) =
      centralRegularSplitCoefficient s hs := by
  funext i
  obtain ⟨x, rfl⟩ := (splitBlockAxes s hs).surjective i
  rcases x with x | ⟨j, v⟩
  · exact Fin.elim0 x
  · unfold lemma47SplitAxis
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    change splitBlockParameter s hs j = centralRegularSplitCoefficient s hs (splitBlockFiber s hs j v).val
    unfold splitBlockParameter centralRegularSplitCoefficient
    rw [(splitBlockFiber s hs j v).property]

/-- In the real diagonal coordinates of the prescribed split element, the
full compact stabilizer has a separating family of real evaluations. -/
theorem centralOrdinaryDiagonalCompactRealPoints_separating :
    SeparatingPointFamily
      (fun f : lemma47SplitCompactCoordinate (centralRegularSplitCoefficient s hs) →ₐ[ℝ] ℝ ↦
        complexPoint _ f) := by
  rw [← splitBlockAxis_eq s hs]
  exact lemma47SplitCompactRealPoints_separating (R := s) (j := n - 2 * s) (b := 0) (m := 0)
    (splitBlockAxes s hs) (splitBlockParameter s hs)
    (splitBlockParameter_pos s hs) (splitBlockParameter_injective s hs)

/-- Real points of the full original compact inducing subgroup separate
the complexified regular functions on that subgroup. -/
theorem centralOrdinaryCompactRealPoints_separating :
    SeparatingPointFamily (fun p : centralOriginalOrdinaryCompactCoordinateAlgebra s hs →ₐ[ℝ] ℝ ↦
      complexPoint _ p) := by
  apply (complexPointFamily_separating_iff
    (fun p : centralOriginalOrdinaryCompactCoordinateAlgebra s hs →ₐ[ℝ] ℝ ↦ p)).mpr
  intro a b h
  let f := centralOrdinaryCompactDiagonalPullback s hs
  apply centralOrdinaryCompactDiagonalPullback_injective s hs
  exact (complexPointFamily_separating_iff
    (fun p : lemma47SplitCompactCoordinate (centralRegularSplitCoefficient s hs) →ₐ[ℝ] ℝ ↦ p)).mp
      (centralOrdinaryDiagonalCompactRealPoints_separating s hs) (f a) (f b) (fun p ↦ h (p.comp f))

end ClassicalFPP.SectionFour
