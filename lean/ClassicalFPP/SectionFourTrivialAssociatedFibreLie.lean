import ClassicalFPP.SectionFourTrivialAssociatedCoefficient
import ClassicalFPP.SectionFourTrivialExchangeLieBlock

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Matrix TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n r : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (e : Fin r ⊕ I ≃ Fin n) (ε : Fin n → Bool)

local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "σ" => exchangeSignedAxes ε
local notation:max "axisPos" i:arg => σ (Sum.inl (e (Sum.inl i)))
local notation:max "axisNeg" i:arg => σ (Sum.inr (e (Sum.inl i)))
local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "A" => symplecticComplexification (I := Fin n)
local notation "J" => signedExchangeSymplecticLieBlock e ε
local notation:max "p" a:arg => lemma47OriginalSplitParabolicLie n a

variable (x a : Fin n → ℝ) (hp : ∀ i j : Fin n ⊕ Fin n,
  OrdinaryInduction.splitDiagonalWeights (R := ℝ) a i =
    OrdinaryInduction.splitDiagonalWeights (R := ℝ) a j ↔
  OrdinaryInduction.splitDiagonalWeights (R := ℝ) x i =
    OrdinaryInduction.splitDiagonalWeights (R := ℝ) x j)

local notation "associatedProjection" => (samePartitionLeviHom x a hp).comp (lemma47OriginalSplitLeviProjection n a)

include hp in
/-- On a fine eigenspace of an associated parabolic, the projected Lie
algebra element has the original entries on the entire fine eigenspace. -/
theorem lemma47AssociatedLeviProjection_fibreEntry (c : ℝ) (X : p a)
    (i j : lemma47SplitFibre x c) :
    lemma47SplitFibreLieHom x c (associatedProjection X) i j = (A X.val).val i.val j.val := by
  change (A ((lemma47OriginalSplitLeviProjection n a) X).val).val i.val j.val = _
  rw [lemma47OriginalSplitLeviProjection_entry]
  have heq := (hp i.val j.val).mpr (i.property.trans j.property.symm)
  exact if_pos heq

include hp in
/-- A fine eigenspace disjoint from the two signed copies of the active
axes has zero action in the associated Levi projection. -/
theorem signedExchange_associatedFibreLieHom_eq_zero (c : ℝ)
    (hdisj : ∀ i : Fin r, w x (axisPos i) ≠ c ∧ w x (axisNeg i) ≠ c)
    (Y : M) (hY : J Y ∈ p a) :
    lemma47SplitFibreLieHom x c (associatedProjection ⟨J Y, hY⟩) = 0 := by
  ext i j
  rw [lemma47AssociatedLeviProjection_fibreEntry x a hp]
  obtain ⟨i', hi'⟩ := (σ).surjective i.val
  obtain ⟨j', hj'⟩ := (σ).surjective j.val
  rw [← hi', ← hj', signedExchangeSymplecticLieBlock_entry, Matrix.zero_apply]
  have hi : w x (σ i') = c := by rw [hi']; exact i.property
  have hj : w x (σ j') = c := by rw [hj']; exact j.property
  suffices hz : (symplecticLeviMatrix (exchangeBlockMatrix e Y)) i' j' = 0 by rw [hz, mul_zero]
  rcases i' with i' | i' <;> rcases j' with j' | j'
  · by_contra hne
    obtain ⟨k, _, hk, _, _⟩ := exchangeBlockMatrix_nonzero e Y i' j' hne
    exact (hdisj k).1 (hk ▸ hi)
  · rfl
  · rfl
  · change -exchangeBlockMatrix e Y j' i' = 0
    rw [neg_eq_zero]
    by_contra hne
    obtain ⟨k, _, hk, _, _⟩ := exchangeBlockMatrix_nonzero e Y j' i' hne
    exact (hdisj k).2 (hk ▸ hj)

/-- The entries of the two paired active matrix blocks in the original
positive-axis coordinates. A common change of sign gives the negative
transpose. -/
theorem signedExchange_originalPositiveEntry (Y : M) (s : Bool) (i j : Fin r)
    (hi : ε (e (.inl i)) = s) (hj : ε (e (.inl j)) = s) :
    (A (J Y)).val (.inl (e (.inl i))) (.inl (e (.inl j))) =
      if s then -Y j i else Y i j := by
  cases s
  · have hs (k : Fin r) (h : ε (e (.inl k)) = false) :
        σ (.inl (e (.inl k))) = .inl (e (.inl k)) := by simp [exchangeSignedAxes, h]
    rw [← hs i hi, ← hs j hj, signedExchangeSymplecticLieBlock_entry]
    simp [exchangeAxisSign, hi, hj, symplecticLeviMatrix, exchangeBlockMatrix]
  · have hs (k : Fin r) (h : ε (e (.inl k)) = true) :
        σ (.inr (e (.inl k))) = .inl (e (.inl k)) := by simp [exchangeSignedAxes, h]
    rw [← hs i hi, ← hs j hj, signedExchangeSymplecticLieBlock_entry]
    simp [exchangeAxisSign, symplecticLeviMatrix, exchangeBlockMatrix]

end ClassicalFPP.SectionFour
