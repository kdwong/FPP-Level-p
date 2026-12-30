import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionSevenRealization
import ClassicalFPP.SectionSevenPositive

/-! Proposition 7.2, Lemma 7.3 and the two deformations on the
signed infinitesimal coordinates of an algebraic module. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionFive (ResidualPosition minusculeShift)
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3000
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing
variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b}
  {A₀ g : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P₀ : CartanPair A₀ g} [ρP₀ : P₀.pairCoordinates.Presentation] {D : CompactWeightData P₀} {X : HC.{0} ρP₀.pair}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)} {μ : CompactType A₀}
  {h23 : ABPTV.Theorem23Statement P₀}
  {v : FullIndex a b ε δ → ℝ}

/-- Every positive coordinate occurs in its own block in a
fundamental chain with the indicated algebraic factor position. -/
def PositiveFactors (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (X : HC.{0} ρP₀.pair) (μ : CompactType A₀) (h23 : ABPTV.Theorem23Statement P₀)
    (α : Weight a) (β : Weight b) (ε δ : ℕ) (v : FullIndex a b ε δ → ℝ) : Prop :=
  ∀ i, 0 < contents α β ε δ i → ∃ (T : Chain α β ε δ v) (k : Fin T.d.length),
    T.At i k ∧ T.Located e X μ h23

/-- Minimal induction at the zero block. There is no condition
when the zero block has no admissible movement. -/
def MinimalInduction (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (X : HC.{0} ρP₀.pair) (μ : CompactType A₀) (h23 : ABPTV.Theorem23Statement P₀)
    (α : Weight a) (β : Weight b) (ε δ : ℕ) (v : FullIndex a b ε δ → ℝ) : Prop :=
  let R := lines ((ε + δ) % 2) (contents α β ε δ) v
  ∀ I, LineMotion R.d R.x I → LineRealization e X μ h23 α β ε δ R.d R.x I

/-- The exceptional induction in mixed parity, with the correspondence
between the plane factors and the signed coordinates. We only require
the compact and ordinary induction data for a selected increase after
permuting planes of equal degree. -/
def ExceptionalInduction (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (X : HC.{0} ρP₀.pair) (μ : CompactType A₀) (h23 : ABPTV.Theorem23Statement P₀)
    (α : Weight a) (β : Weight b) (ε δ : ℕ) (v : FullIndex a b ε δ → ℝ) : Prop :=
  ε = 0 → δ = 1 → ∀ w : FullIndex a b 0 1 → ℝ, (∀ i, w (.inl i) = v (.inl i)) →
    ∀ (C : Cut α β) h, Exceptional (contents α β 0 1) w h →
      ∃ x, Parameters C w x ∧ ∀ π : Equiv.Perm (Fin (rank α β)),
        (∀ i, C.degree (π i) = C.degree i) → ∀ j, Selected C (x ∘ π) h j →
          PlaneRealization e X μ h23 C (x ∘ π) h j

variable (hr : RealRows e) (rule : SpinVectorRule e ε δ)
    (hα : Antitone α) (hβ : Antitone β)
    (hμ : D.IsHighestWeight μ (spinRows e α β))
    (hlow : D.IsLowest (ABPTV.inCoordinates ρP₀ X).coaction μ)
    (H : ABPTV.InvariantHermitianForm ρP₀ X) (hH : H.Nondegenerate)

include hr rule hα hβ hμ hlow hH in
/-- Proposition 7.2. The two parity parameters are ordered with
the even row first in mixed parity. The absence of a good-range
separation is used only for the ordinary and terminal gap arguments. -/
theorem proposition72 [Nonempty (FullIndex a b ε δ)] (order : ε ≤ δ) (hd : δ ≤ 1)
    (hz : (lines ((ε + δ) % 2) (contents α β ε δ) v).SplitZero)
    (out : IntegralDatum.Violation ((ε + δ) % 2) v)
    (good : ¬ IntegralDatum.Separated (contents α β ε δ) v)
    (chains : PositiveFactors e X μ h23 α β ε δ v)
    (minimal : MinimalInduction e X μ h23 α β ε δ v)
    (hn : ¬ IndefiniteOn H.toForm (ABPTV.firstLevel ρP₀ D X)) :
    ε = 0 ∧ δ = 1 ∧ Cut α β ∧ ∃ h, Exceptional (contents α β ε δ) v h := by
  refine reduction_of_split_zero hα hβ order hd hz out ?_ good ?_
  · refine positive_estimates_of_factors (h23 := h23) hr rule hα hβ hμ hlow H hH
      (order.trans hd) hd (by omega) ?_ hn
    intro i hi
    obtain ⟨T, k, hi, loc⟩ := chains i hi
    exact ⟨T, hi.contains, loc⟩
  intro R I M
  exact hn (minimal_transfer hr rule hα hβ hμ hlow H hH M (minimal I M))

include hr hμ hlow hH in
theorem negative_blocks {w : FullIndex a b 0 1 → ℝ} {h : ℝ} (C : Cut α β)
    (mixed : SpinVectorRule e 0 1) (E : Exceptional (contents α β 0 1) w h)
    (chains : PositiveFactors e X μ h23 α β 0 1 w)
    (hn : ¬ IndefiniteOn H.toForm (ABPTV.firstLevel ρP₀ D X)) :
    NegativeBlocks C w := by
  intro i _
  obtain ⟨T, k, hi, loc⟩ := chains i (E.positive i)
  refine ⟨T, k, hi, ?_⟩
  intro u j t witness
  by_contra ok
  exact hn (positive_indefinite hr mixed C.even C.odd hμ hlow H hH le_rfl loc ok witness)

include hr hμ hlow hH in
/-- Lemma 7.3 for the retained parameter. The first index of
least moving degree is free in the original ambient rows. -/
theorem lemma73 {w : FullIndex a b 0 1 → ℝ} {h : ℝ} {C : Cut α β}
    {x : Fin (rank α β) → ℝ} (mixed : SpinVectorRule e 0 1)
    (E : Exceptional (contents α β 0 1) w h) (R : Parameters C w x)
    (good : ¬ IntegralDatum.Separated (contents α β 0 1) w)
    (chains : PositiveFactors e X μ h23 α β 0 1 w)
    (hn : ¬ IndefiniteOn H.toForm (ABPTV.firstLevel ρP₀ D X)) :
    ∃ (π : Equiv.Perm (Fin (rank α β))) (j : Fin (rank α β)),
      (∀ i, C.degree (π i) = C.degree i) ∧ Parameters C w (x ∘ π) ∧
      Planes (multiplicity α β) C.degree (x ∘ π) h ∧ Selected C (x ∘ π) h j := by
  have bad := negative_blocks hr hμ hlow H hH C mixed E chains hn
  obtain ⟨j, hj⟩ := (R.planes E).choose (R.exists_moving E bad good)
  obtain ⟨π, he, _, moves, first⟩ := hj.permute
  exact ⟨π, j, he, R.permute π he, (R.planes E).permute π he,
    first, moves, R.free E bad hj⟩

include hr rule hα hβ hμ hlow hH in
theorem spin_cases [Nonempty (FullIndex a b ε δ)] (order : ε ≤ δ) (hd : δ ≤ 1)
    (hz : (lines ((ε + δ) % 2) (contents α β ε δ) v).SplitZero)
    (out : IntegralDatum.Violation ((ε + δ) % 2) v)
    (good : ¬ IntegralDatum.Separated (contents α β ε δ) v)
    (chains : PositiveFactors e X μ h23 α β ε δ v)
    (minimal : MinimalInduction e X μ h23 α β ε δ v)
    (planes : ExceptionalInduction e X μ h23 α β ε δ v) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP₀ D X) := by
  by_contra hn
  obtain ⟨rfl, rfl, C, h, E⟩ := proposition72 hr rule hα hβ hμ hlow H hH order hd hz
    out good chains minimal hn
  obtain ⟨x, R, loc⟩ := planes rfl rfl v (fun _ ↦ rfl) C h E
  obtain ⟨π, j, he, _, B, sel⟩ := lemma73 hr hμ hlow H hH rule E R good chains hn
  exact hn (plane_transfer hr rule hμ hlow H hH B sel (loc π he j sel))

end ClassicalFPP.SectionSeven
