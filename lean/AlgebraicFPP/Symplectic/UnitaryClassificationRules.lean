import AlgebraicFPP.Symplectic.IntervalInduction
import AlgebraicFPP.Symplectic.PacketSeparation
import AlgebraicFPP.Symplectic.ConjugateSeriesProof
import AlgebraicFPP.Symplectic.UnitaryConjugateSeries
import AlgebraicFPP.Symplectic.UnitaryReversalPacket
import AlgebraicFPP.Symplectic.UnitaryIntervalTheorem
import AlgebraicFPP.Symplectic.UnitaryDualForms
import AlgebraicFPP.Symplectic.UnitaryHighestUnique
import ClassicalFPP.SectionFourActualUnitaryPredicateTransport

/-! Section 3 in terms of the interval results and the actions of
conjugation and parallelogram reversal on the classified parameters. -/

noncomputable section
open CategoryTheory ClassicalFPP.SectionFour ClassicalFPP.UnitaryPieri
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}

namespace UnitaryMatrixCoordinates
variable {F : UnitarySignatureContext P p q} (C : UnitaryMatrixCoordinates F)

/-- The remaining unitary hypotheses. Use Theorem 2.3 on the inducing
interval, and the tempered generators of Wong, Example 4.9, with the lowest-type parametrization of Proposition 4.5 and Definition 4.7.
Conjugation of the induced series follows from the defining adjunctions. -/
structure ClassificationRules : Prop where
  stages : F.IntervalInduction
  tempered : ∀ d : UnitaryBlockDatum p q, d.IsValid → Nonempty (C.TemperedInduction d)

theorem ClassificationRules.induction {C' : UnitaryMatrixCoordinates F} (h : C'.ClassificationRules) :
    F.CompactInductionInputs := h.stages.compact

theorem ClassificationRules.packet {C' : UnitaryMatrixCoordinates F} (h : C'.ClassificationRules)
    (d : UnitaryBlockDatum p q) (hd : d.IsValid) : Nonempty (C'.TemperedPacket d) :=
  (h.tempered d hd).map TemperedInduction.packet

theorem ClassificationRules.positive (h : C.ClassificationRules) (std : C.IsStandard)
    (d : UnitaryBlockDatum p q) (k : Fin d.length) (hd : d.IsValid)
    (hx : ∀ i, 0 < (d.block k).exponent i) :
    Nonempty (F.representation d ≅ F.representation (d.reversed k)) := by
  obtain ⟨R⟩ := h.packet d hd
  exact R.positive std hd k hx

theorem unitary_inputs (std : C.IsStandard) (h : C.ClassificationRules) : F.UnitaryInputs := by
  have low (d : UnitaryBlockDatum p q) k (hd : d.IsValid)
      (e : F.representation d ≅ F.representation (d.reversed k)) :
      F.IsLowest d (d.reversed k).lowestWeight :=
    (F.isLowestOnModule_pairIso_iff e _).mpr
      ((std.2.2 _ (unitaryDatum_reversed_isValid d k hd)).1)
  have pos (d : UnitaryBlockDatum p q) k (hd : d.IsValid)
      (hk : (d.block k).IsParallelogram) (hl : F.IsLowest d (d.reversed k).lowestWeight) :
      ∀ i, 0 < (d.block k).exponent i := by
    intro i
    obtain ⟨R⟩ := h.packet d hd
    exact lt_of_le_of_ne ((hd.1 k).2.2.2 i) fun he ↦ R.singular std hd k hk ⟨i,he.symm⟩ hl
  refine ⟨C.boundary_of_intervals std h.induction.intervals,?_,?_,
    UnitarySignatureContext.dual_forms_of_conjugate (points_separate_product C.compact)
      C std C.compact.highest_unique
      (C.conjugateParameters_of_series (points_separate_product C.compact) std
        C.compact.highest_unique (C.conjugate_series _ std) h.packet)⟩
  · intro d k hd hk
    exact ⟨fun ⟨e⟩ ↦ low d k hd e, fun hl ↦ ClassificationRules.positive C h std d k hd (pos d k hd hk hl)⟩
  intro d k hd hk
  refine ⟨pos d k hd hk, fun hx ↦ ?_⟩
  obtain ⟨e⟩ := ClassificationRules.positive C h std d k hd hx
  exact low d k hd e

end UnitaryMatrixCoordinates

theorem standardUnitaryTheorem31_of_classification
    (h : ∀ (F : UnitarySignatureContext P p q) (C : UnitaryMatrixCoordinates F),
      C.IsStandard → C.ClassificationRules) :
    StandardUnitaryTheorem31Statement (p := p) (q := q) P :=
  standardUnitaryTheorem31 (fun F C hC ↦ C.unitary_inputs hC (h F C hC))

end ClassicalFPP
