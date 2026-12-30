import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionSevenOrthogonalRows
import ClassicalFPP.SectionSevenRationalLine
import ClassicalFPP.SectionSevenRetainedPosition
import ClassicalFPP.SectionSevenCases

/-! Minimal induction in a proper zero block. The product
presentation and the two Cartans refer to the inducing
representation, before any detecting type is selected. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSeven

variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b}
  {A₀ g : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P₀ : CartanPair A₀ g} [ρP₀ : P₀.pairCoordinates.Presentation] {D : CompactWeightData P₀} {X : HC.{0} ρP₀.pair}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)} {μ : CompactType A₀}
  {h23 : ABPTV.Theorem23Statement P₀}
  {c d : ℕ} {x : Fin c → ℝ} {I : Finset (Fin c)} {v : FullIndex a b ε δ → ℝ}

/-- One principal series on a residual factor and the fixed
exterior representation. No family of compact type positions
is required. -/
inductive RetainedSeries (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (X : HC.{0} ρP₀.pair) (μ : CompactType A₀) (h23 : ABPTV.Theorem23Statement P₀)
    (α : Weight a) (β : Weight b) (ε δ d : ℕ) (x : Fin c → ℝ) (I : Finset (Fin c)) : Prop where
  | mk {A B g₁ K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
      [LieRing g₁] [LieAlgebra ℝ g₁] [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁]
      [IsKilling ℂ (ℂ ⊗[ℝ] g₁)] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
      [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
      (P : CartanPair A g₁) [ρP : P.pairCoordinates.Presentation] (S J : Ray → Representations.{0} P.pairCoordinates)
      (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
      (U : CompactType A) (F : Family P κ S J U)
      (D₁ : CompactWeightData P) {Q₁ : ProperThetaStableParabolic P B} [Q₁.ambientPair.Presentation]
      (C₁ : BottomLayerCartan D₁ Q₁)
      {m n : ℕ} (h₁ : m = zeroRank α β ε δ) (h₂ : n = zeroRank β α δ ε)
      {hm : m ≤ a} {hn : n ≤ b}
      (f : Basis (Fin m ⊕ Fin n) ℂ (Dual ℂ D₁.h))
      (rows : OrthogonalRows f ε δ)
      (p : D.h →ₗ[ℂ] D₁.h) (tail : TailProjection e f p hm hn)
      (base : D₁.IsHighestWeight U (spinRows f 0 0))
      (factor : CoveredFactor D X μ (spinRows e α β) h23 D₁ p (spinRows f 0 0)
        (P.pairCoordinatesConjugation F.real) (J origin))
      (symmetry : Inner P ∨ (d = 0 ∧ c % 2 = 1 ∧ Nonempty (SplitData x I P κ S J U)))
      {allowed : CompactType A → Prop} (tensor : RetainedTensor f α β ε δ allowed)
      (test : RationalLineTest d I (restriction F.action) (typeAt κ U) κ allowed)
      (ops : ∀ ν, allowed ν → Nonempty (Intertwiners x I (typeAt κ ν)
        (fun t ↦ compactAt κ (J t)) (LineFactor d x I) (fun _ _ _ ↦ False)))

theorem RetainedSeries.realization (ha : Antitone α) (hb : Antitone β)
    (he : ε ≤ 1) (hd : δ ≤ 1)
    (L : RetainedSeries e X μ h23 α β ε δ d x I) :
    LineRealization e X μ h23 α β ε δ d x I := by
  cases L with
  | mk P S J κ U F D₁ C₁ h₁ h₂ f rows p tail base factor symmetry tensor test ops =>
    refine .mk P S J κ U F _ ?_ (test.toLineTest κ F.separates F.continuous) ops ?_
    · rcases symmetry with hi | ⟨hd₀,hc,hs⟩
      · exact Or.inl hi
      exact Or.inr ⟨hd₀,hc,factor.atOrigin,hs⟩
    exact factor.line_position C₁ F.realization ha hb he hd h₁ h₂ tail
      (F.lowest origin) base tensor (rows.chambers C₁)

/-- The only minimal principal series needed on a proper zero
block are those with admissible motion. -/
def ZeroBlockSeries (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (X : HC.{0} ρP₀.pair) (μ : CompactType A₀) (h23 : ABPTV.Theorem23Statement P₀)
    (α : Weight a) (β : Weight b) (ε δ : ℕ) (v : FullIndex a b ε δ → ℝ) : Prop :=
  let R := lines ((ε + δ) % 2) (contents α β ε δ) v
  ∀ I, LineMotion R.d R.x I → RetainedSeries e X μ h23 α β ε δ R.d R.x I

theorem ZeroBlockSeries.minimal (ha : Antitone α) (hb : Antitone β)
    (he : ε ≤ 1) (hd : δ ≤ 1) (L : ZeroBlockSeries e X μ h23 α β ε δ v) :
    MinimalInduction e X μ h23 α β ε δ v := by
  intro I M
  exact (L I M).realization ha hb he hd

end ClassicalFPP.SectionSeven
