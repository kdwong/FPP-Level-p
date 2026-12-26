import ClassicalFPP.SectionFiveQuaternionicOrdinaryCanonicalFrame
import ClassicalFPP.SectionFourLemma47LeviProduct

/-! The original split family in the standard symplectic Levi coordinates of Section 4. -/

noncomputable section
open Matrix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000

namespace ClassicalFPP.SectionFive

variable (s m : ℕ)
local notation "I" => Fin s ⊕ Fin s
local notation "A" => Fin m ⊕ I
local notation "K" => (Fin (s + m) ⊕ Fin s) ⊕ (Fin (s + m) ⊕ Fin s)
local notation "E" => quaternionicOrdinaryEigenCoordinates s m
local notation "C" => quaternionicOrdinaryCanonicalTupleCoordinates s m

/-- The positive split weights are zero on the residual axes and repeat
each line parameter on its two defining complex coordinates. -/
def quaternionicOrdinaryCanonicalSplitWeights (d : Fin s → ℝ) : A → ℝ :=
  Sum.elim (fun _ ↦ 0) (Sum.elim d d)

/-- The standard symplectic diagonal has these positive weights and
their negatives on the symplectic dual coordinates. -/
def quaternionicOrdinaryCanonicalSplitEigenvalues (d : Fin s → ℝ) : A ⊕ A → ℝ :=
  OrdinaryInduction.splitDiagonalWeights (R := ℝ)
    (quaternionicOrdinaryCanonicalSplitWeights s m d)

/-- The same canonical symplectic frame diagonalizes the entire original
real split family, with the exact standard Levi weights. -/
theorem quaternionicOrdinaryCanonicalEigenCoordinates_split_action
    (d : Fin s → ℝ) (v : K → ℂ) :
    let F := quaternionicOrdinaryCanonicalEigenCoordinates s m
    F ((quaternionicResidualSplitElement s m d).val.val.mulVec v) =
      fun i ↦ (quaternionicOrdinaryCanonicalSplitEigenvalues s m d i : ℂ) * F v i := by
  intro F
  have h := quaternionicOrdinaryEigenCoordinates_split_action s m d v
  change (E) ((quaternionicResidualSplitElement s m d).val.val.mulVec v) = _ at h
  change (C) ((E) ((quaternionicResidualSplitElement s m d).val.val.mulVec v)) = _
  rw [h]
  funext i
  rcases i with (z | (i | i)) | (z | (i | i))
  · simp [quaternionicOrdinaryCanonicalTupleCoordinates,
      quaternionicOrdinaryCanonicalSplitEigenvalues, quaternionicOrdinaryCanonicalSplitWeights,
      OrdinaryInduction.splitDiagonalWeights]
  · rfl
  · rfl
  · simp [quaternionicOrdinaryCanonicalTupleCoordinates,
      quaternionicOrdinaryCanonicalSplitEigenvalues, quaternionicOrdinaryCanonicalSplitWeights,
      OrdinaryInduction.splitDiagonalWeights]
  · change -((d i : ℂ) * ((E) v).2.2 (.inr i)) =
      ((-d i : ℝ) : ℂ) * ((E) v).2.2 (.inr i)
    rw [Complex.ofReal_neg, neg_mul]
  · change -(-((d i : ℂ) * ((E) v).2.2 (.inl i))) =
      ((-d i : ℝ) : ℂ) * (-((E) v).2.2 (.inl i))
    simp only [Complex.ofReal_neg, neg_mul, mul_neg, neg_neg]

/-- The positive axes used in Section 4, with one two-dimensional block
per quaternionic line, are precisely the prescribed canonical axes. -/
def quaternionicOrdinaryCanonicalPositiveIndices :
    (Fin m ⊕ (Σ _ : Fin s, Fin 1 ⊕ Fin 1)) ≃ A :=
  Equiv.sumCongr (Equiv.refl (Fin m))
    ((Equiv.sigmaEquivProd (Fin s) (Fin 1 ⊕ Fin 1)).trans
      ((Equiv.prodComm (Fin s) (Fin 1 ⊕ Fin 1)).trans (symplecticLineIndices (Fin s))))

/-- The full signed split diagonal agrees exactly with the diagonal in
the general Section 4 Levi decomposition, not merely with its eigenvalue set. -/
theorem quaternionicOrdinaryCanonicalPositiveIndices_weights
    (d : Fin s → ℝ)
    (u : (Fin m ⊕ (Σ _ : Fin s, Fin 1 ⊕ Fin 1)) ⊕
      (Fin m ⊕ (Σ _ : Fin s, Fin 1 ⊕ Fin 1))) :
    quaternionicOrdinaryCanonicalSplitEigenvalues s m d
        ((Equiv.sumCongr (quaternionicOrdinaryCanonicalPositiveIndices s m)
          (quaternionicOrdinaryCanonicalPositiveIndices s m)) u) =
      SectionFour.lemma47LeviSplitWeights (Z := Fin m) (fun _ : Fin s ↦ Fin 1 ⊕ Fin 1) d u := by
  rcases u with (z | ⟨i, j | j⟩) | (z | ⟨i, j | j⟩) <;> rfl

end ClassicalFPP.SectionFive
