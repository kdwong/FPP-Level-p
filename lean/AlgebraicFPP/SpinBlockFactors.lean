import AlgebraicFPP.SpinResidual
import AlgebraicFPP.SpinParametersUnique
import AlgebraicFPP.UnitaryBlockSpectrum
import ClassicalFPP.SectionSevenCases

/-! From complete spectra of the unitary factors to the genuine residual parameters. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFive (minusculeShift CompactRealization)
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSeven

variable {a b : ℕ} {α : Weight a} {β : Weight b}
  {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P₀ : CartanPair A₀ g₀} [ρP₀ : P₀.pairCoordinates.Presentation] {D : CompactWeightData P₀} {X : HC.{0} ρP₀.pair}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)} {μ : CompactType A₀}
  {h23 : ABPTV.Theorem23Statement P₀} {C : Cut α β} {j : Fin (rank α β)}

variable {ε δ : ℕ} {v : FullIndex a b ε δ → ℝ}

local notation "c" => contents α β ε δ

/-- Each fundamental chain is placed on complete compact blocks.
The parameter comparison is the equality of the two multisets of
differences at the given content. -/
def PositiveBlockFactors (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (X : HC.{0} ρP₀.pair) (μ : CompactType A₀) (h23 : ABPTV.Theorem23Statement P₀)
    (α : Weight a) (β : Weight b) (ε δ : ℕ) (v : FullIndex a b ε δ → ℝ) : Prop :=
  ∀ i, 0 < contents α β ε δ i → ∃ (T : Chain α β ε δ v) (k : Fin T.d.length),
    contents α β ε δ i = (T.d.block k).content - T.s ∧
    BlockSpectrum (contents α β ε δ) v (T.d.block k) T.s ∧ T.Located e X μ h23

theorem PositiveBlockFactors.positive (h : PositiveBlockFactors e X μ h23 α β ε δ v) :
    PositiveFactors e X μ h23 α β ε δ v := by
  intro i hi
  obtain ⟨T,k,hc,hb,loc⟩ := h i hi
  exact ⟨T,k,⟨hc,hb.entry i hc⟩,loc⟩

theorem PositiveBlockFactors.symmetric (h : PositiveBlockFactors e X μ h23 α β ε δ v) :
    SymmetricDifferences (c) (fun i ↦ v i - (c) i) := by
  apply symmetric_differences_of_blocks
  · rintro ((i | i) | z)
    · exact le_max_left _ _
    · exact le_max_left _ _
    exact le_rfl
  intro i hi
  obtain ⟨T,k,hc,hb,_⟩ := h i hi
  exact ⟨T.d.block k,T.s,hc,hb⟩

/-- The only residual induction inputs are a principal series for
the zero block or an induction on a specified list of planes. -/
def ResidualInductions (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (X : HC.{0} ρP₀.pair) (μ : CompactType A₀) (h23 : ABPTV.Theorem23Statement P₀)
    (α : Weight a) (β : Weight b) (ε δ : ℕ) (v : FullIndex a b ε δ → ℝ) : Prop :=
  if ∃ i, contents α β ε δ i = 0 then OrientedZeroSeries e X μ h23 α β ε δ v
  else ε = 0 → δ = 1 → ∀ (C : Cut α β) h,
    Exceptional (contents α β 0 1) (mixedValues v) h →
    ∀ x, Parameters C (mixedValues v) x →
      ∀ j, Selected C x h j → PlaneSeries e X μ h23 C x h j

/-- The fundamental chains determine the exceptional plane parameters
up to reordering planes of the same degree. Consequently the existence
of those parameters need not be included in the induction theorem. -/
theorem PositiveBlockFactors.residual_iff (h : PositiveBlockFactors e X μ h23 α β ε δ v) :
    ResidualSeries e X μ h23 α β ε δ v ↔ ResidualInductions e X μ h23 α β ε δ v := by
  unfold ResidualSeries ResidualInductions
  split
  · exact Iff.rfl
  constructor
  · intro series hε hδ C t bad y hy
    obtain ⟨x,hx,hseries⟩ := series hε hδ C t bad
    obtain ⟨π,hπ,he⟩ := hx.permute_iff.mp hy
    rw [he]
    exact hseries π hπ
  · rintro series rfl rfl C t bad
    have hv : mixedValues v = v := by
      funext i
      rcases i with i | ⟨i,_⟩
      · rfl
      exact i.elim0
    obtain ⟨x,hx⟩ := C.parameters_of_symmetry v h.symmetric
    have hx' : Parameters C (mixedValues v) x := by rw [hv]; exact hx
    exact ⟨x,hx',fun π hπ ↦ series rfl rfl C t bad _ (hx'.permute π hπ)⟩

end ClassicalFPP.SectionSeven
