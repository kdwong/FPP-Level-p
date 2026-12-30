import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.SpinPlaneSeries
import AlgebraicFPP.SpinRetainedOrdinary

/-! Proposition 7.2 and Lemma 7.3. At the selected grading only
one of the two residual principal series can be needed. -/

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

/-- Mixed parity has no additional Cartan direction. -/
def mixedValues (v : FullIndex a b ε δ → ℝ) : FullIndex a b 0 1 → ℝ :=
  Sum.elim (fun i ↦ v (.inl i)) (fun i ↦ i.1.elim0)

/-- The zero block uses the line exponents. If all contents are
positive, a residual principal series is needed only for the mixed
terminal violation. Its exponents are specified up to permutations
of planes of equal degree. -/
def ResidualSeries (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (X : HC.{0} ρP₀.pair) (μ : CompactType A₀) (h23 : ABPTV.Theorem23Statement P₀)
    (α : Weight a) (β : Weight b) (ε δ : ℕ) (v : FullIndex a b ε δ → ℝ) : Prop :=
  if ∃ i, contents α β ε δ i = 0 then OrientedZeroSeries e X μ h23 α β ε δ v
  else ε = 0 → δ = 1 → ∀ (C : Cut α β) h,
    Exceptional (contents α β 0 1) (mixedValues v) h →
    ∃ x, Parameters C (mixedValues v) x ∧
      ∀ π : Equiv.Perm (Fin (rank α β)), (∀ i, C.degree (π i) = C.degree i) →
        ∀ j, Selected C (x ∘ π) h j → PlaneSeries e X μ h23 C (x ∘ π) h j

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P₀ B} [Q.ambientPair.Presentation] (T : BottomLayerCartan D Q)

include T in
theorem ResidualSeries.inductions (ha : Antitone α) (hb : Antitone β)
    (he : ε ≤ 1) (hd : δ ≤ 1) (L : ResidualSeries e X μ h23 α β ε δ v) :
    MinimalInduction e X μ h23 α β ε δ v ∧
    ExceptionalInduction e X μ h23 α β ε δ v := by
  unfold ResidualSeries at L
  constructor
  · intro I M
    obtain ⟨i,_⟩ := M.nonempty
    let k := zeroEnum (contents α β ε δ) i
    have hz : ∃ j, contents α β ε δ j = 0 := ⟨k.val, (Finset.mem_filter.mp k.property).2⟩
    rw [if_pos hz] at L
    exact L.minimal ha hb he hd I M
  rintro rfl rfl w hw C h bad
  have ne : ¬ ∃ i, contents α β 0 1 i = 0 := by
    rintro ⟨i,hi⟩
    exact (bad.positive i).ne hi.symm
  have eq : mixedValues v = w := by
    funext i
    rcases i with i | ⟨i,_⟩
    · exact (hw i).symm
    exact i.elim0
  rw [if_neg ne,eq] at L
  obtain ⟨x,hx,series⟩ := L rfl rfl C h bad
  exact ⟨x,hx,fun π hπ j hj ↦ (series π hπ j hj).realization T⟩

end ClassicalFPP.SectionSeven
