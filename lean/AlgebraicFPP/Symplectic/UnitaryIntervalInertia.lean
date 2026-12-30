import AlgebraicFPP.Symplectic.DiagonalValue
import AlgebraicFPP.Symplectic.PieriRows
import AlgebraicFPP.Symplectic.UnitaryCompactInterval
import ClassicalFPP.SectionFiveUnitaryIntervals

/-! Local induction along constant rows and the two bottom-layer indices. -/

noncomputable section
open scoped TensorProduct Classical
open ClassicalFPP.UnitaryBlockDatum ClassicalFPP.UnitaryRows
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.UnitarySignatureContext

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  (F : UnitarySignatureContext P p q)

open UnitaryPieri in
private theorem shift_dominant {μ : UnitaryWeight p q} (hμ : μ.IsDominantIntegral)
    {ε : UnitaryDirection} {i : Fin p} {j : Fin q} (h : μ.DirectionalStrict ε i j) :
    (μ.shift ε i j).IsDominantIntegral := by
  obtain ⟨a,b,ha,hb,rfl⟩ := integral_rows hμ
  cases ε with
  | plus =>
    rw [shift_plus]
    exact dominant_rows (up_dominant ha h.1) (down_dominant hb h.2)
  | minus =>
    rw [shift_minus]
    exact dominant_rows (down_dominant ha h.1) (up_dominant hb h.2)

/-- The compact-picture and bottom-layer hypotheses are required only
on a constant row with at least one moving coordinate. The comparison
with the original representation is just the pair of index inequalities
of Theorem 2.3, with the spectator types fixed at their lowest types. -/
def CompactInductionInputs : Prop :=
  ∀ d : UnitaryBlockDatum p q, d.IsValid → ∀ a b r, a ≤ b → d.Flat a b r →
    (∃ S, d.Initial a b S) → ∃ Q : LocalForm,
      (∀ S, d.Initial a b S → ∀ i ∈ S, Nonempty (d.IntervalPicture a b r S i Q)) ∧
      ∀ H, F.Normalized d H → ∀ i j, d.IsChainDirection a b (direction r) i j →
        d.lowestWeight.DirectionalStrict (direction r) i j →
        ∀ hτ, inertia (matrixSesquilinear Q.gram) ⊤ ≤
          inertia H.toForm (F.weightSpace d (d.lowestWeight.shift (direction r) i j) hτ)

private def LocalTransfer (d : UnitaryBlockDatum p q) (a b : Fin d.length)
    (r : Bool) (Q : LocalForm) : Prop :=
  (∀ H, F.Normalized d H → ∀ i j, d.IsChainDirection a b (direction r) i j →
    d.lowestWeight.DirectionalStrict (direction r) i j →
    ∀ v, ∃ hτ, ∃ w ∈ F.weightSpace d (d.lowestWeight.shift (direction r) i j) hτ,
      (H.toForm w w).re = matrixRealQuadratic Q.gram v) ∧
  (a ≤ b → d.Flat a b r → ∀ S, d.Initial a b S →
    ∀ i ∈ S, Nonempty (d.TerminalActions a b r S i Q))

variable {F}

private theorem local_transfer (h : F.CompactInductionInputs) (d : UnitaryBlockDatum p q)
    (hd : d.IsValid) (a b : Fin d.length) (r : Bool) : ∃ Q, F.LocalTransfer d a b r Q := by
  by_cases hal : a ≤ b ∧ d.Flat a b r ∧ ∃ S, d.Initial a b S
  · obtain ⟨Q,pic,idx⟩ := h d hd a b r hal.1 hal.2.1 hal.2.2
    refine ⟨Q,?_,?_⟩
    · intro H norm i j ends strict v
      have hτ := shift_dominant hd.2.2.2.2.2.2 strict
      refine ⟨hτ,?_⟩
      exact diagonalValue_of_inertia_le (idx H norm i j ends strict hτ) ⟨v,Submodule.mem_top⟩
    intro _ flat S init i hi
    exact (pic S init i hi).map fun R ↦ R.terminal hd flat
  refine ⟨⟨0,0,Matrix.isHermitian_zero⟩,?_,?_⟩
  · intro H _ i j _ strict v
    refine ⟨shift_dominant hd.2.2.2.2.2.2 strict,0,Submodule.zero_mem _,?_⟩
    simp [matrixRealQuadratic_apply]
  intro ab flat S init
  exact (hal ⟨ab,flat,S,init⟩).elim

/-- A single compact-induction assertion on intervals suffices also when
the complete datum has several fundamental chains. -/
theorem CompactInductionInputs.chainIntervals (h : F.CompactInductionInputs) :
    F.ChainIntervals := by
  intro d hd
  choose Q tr using local_transfer h d hd
  refine ⟨Q,⟨?_,?_⟩,?_⟩
  · exact fun H norm a b r _ ↦ (tr a b r).1 H norm
  · exact fun a b r ab _ flat _ ↦ (tr a b r).2 ab flat
  exact fun a b r ab _ flat _ ↦ (tr a b r).2 ab.le flat

theorem CompactInductionInputs.intervals (h : F.CompactInductionInputs)
    (d : UnitaryBlockDatum p q) (hd : d.IsValid) : ∃ Q, F.IntervalResults d Q := by
  obtain ⟨Q,I,_⟩ := h.chainIntervals d hd
  exact ⟨Q,I⟩

end ClassicalFPP.UnitarySignatureContext
