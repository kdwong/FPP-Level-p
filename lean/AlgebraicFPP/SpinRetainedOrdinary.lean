import AlgebraicFPP.SpinOrdinaryPrincipal
import ClassicalFPP.SectionSevenRetainedSeries

/-! Ordinary induction on a proper orthogonal zero block of the selected Levi. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b}
  {A₀ g : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P₀ : CartanPair A₀ g} [ρP₀ : P₀.pairCoordinates.Presentation] {D : CompactWeightData P₀} {X : HC.{0} ρP₀.pair}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)} {μ : CompactType A₀}
  {h23 : ABPTV.Theorem23Statement P₀}
  {c d : ℕ} {x : Fin c → ℝ} {I : Finset (Fin c)} {v : FullIndex a b ε δ → ℝ}

/-- In type D a sign change at the end of a row can leave the
dominant chamber invariant. It suffices to check dominance of the
highest weights, without prescribing the sign of the last coordinate
of the chosen positive element. -/
inductive OrientedRetainedSeries (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (X : HC.{0} ρP₀.pair) (μ : CompactType A₀) (h23 : ABPTV.Theorem23Statement P₀)
    (α : Weight a) (β : Weight b) (ε δ d : ℕ) (x : Fin c → ℝ) (I : Finset (Fin c)) : Prop where
  | regular (R : RetainedSeries e X μ h23 α β ε δ d x I)
  | ordinary {A B g₁ : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
      [LieRing g₁] [LieAlgebra ℝ g₁] [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁]
      [IsKilling ℂ (ℂ ⊗[ℝ] g₁)] (P : CartanPair A g₁) [ρP : P.pairCoordinates.Presentation]
      (Y : HC.{0} ρP.pair) (U : CompactType A) {D₁ : CompactWeightData P}
      {Q₁ : ProperThetaStableParabolic P B} [Q₁.ambientPair.Presentation]
      (C₁ : BottomLayerCartan D₁ Q₁)
      {m n : ℕ} (h₁ : m = zeroRank α β ε δ) (h₂ : n = zeroRank β α δ ε)
      {hm : m ≤ a} {hn : n ≤ b}
      (f : Basis (Fin m ⊕ Fin n) ℂ (Dual ℂ D₁.h))
      (rows : ∀ τ w z, D₁.IsHighestWeight τ (shiftedRows f w z) →
        RowChamber ε (spinCoordinate w) ∧ RowChamber δ (spinCoordinate z))
      (p : D.h →ₗ[ℂ] D₁.h) (tail : TailProjection e f p hm hn)
      (base : D₁.IsHighestWeight U (spinRows f 0 0))
      (factor : CoveredFactor D X μ (spinRows e α β) h23 D₁ p (spinRows f 0 0)
        (P.pairCoordinatesConjugation C₁.realAdjoint) (ABPTV.inCoordinates ρP Y))
      (sym : Inner P ∨ (d = 0 ∧ c % 2 = 1 ∧ ε = 1 ∧ δ = 1))
      {allowed : CompactType A → Prop} (tensor : RetainedTensor f α β ε δ allowed)
      (L : OrdinaryLineData (P := P) Y U ε δ d x I allowed)

theorem OrientedRetainedSeries.realization (ha : Antitone α) (hb : Antitone β)
    (he : ε ≤ 1) (hd : δ ≤ 1) (hd' : d ≤ 1) (hI : I.Nonempty)
    (R : OrientedRetainedSeries e X μ h23 α β ε δ d x I) :
    LineRealization e X μ h23 α β ε δ d x I := by
  cases R with
  | regular R => exact R.realization ha hb he hd
  | ordinary P Y U C₁ h₁ h₂ f rows p tail base factor sym tensor L =>
    cases L with
    | pointwise N Z K S ν ξ J init hP h24 hspan hinter hproj ζ hr hk hζ hZ W hs hsub ho R op ops =>
      subst Y
      letI : MeasurableSpace K.K := borel K.K
      letI : BorelSpace K.K := ⟨rfl⟩
      obtain ⟨F,_,ht⟩ := OrdinarySpinRows.family_of_pointwise N Z K S ν ξ J hP h24 hspan hinter hproj ζ
        hr hk hζ hZ W hs hsub ho hd' hI R
      refine .mk P (ordinaryRay N Z (splitLine N S ν ξ)) (fun t ↦ ABPTV.inCoordinates (P := P.pairCoordinates) (inferInstance : P.pairCoordinates.Presentation) (J t))
        K.complexPoints U F _ ?_ (ht.toLineTest K.complexPoints F.separates F.continuous) ops ?_
      · rcases sym with h|⟨h₃,h₄,h₅,h₆⟩
        · exact Or.inl h
        exact Or.inr ⟨h₃,h₄,factor.atOrigin,op h₅ h₆⟩
      exact factor.line_position C₁ F.realization ha hb he hd h₁ h₂ tail
        (F.lowest origin) base tensor rows

def OrientedZeroSeries (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (X : HC.{0} ρP₀.pair) (μ : CompactType A₀) (h23 : ABPTV.Theorem23Statement P₀)
    (α : Weight a) (β : Weight b) (ε δ : ℕ) (v : FullIndex a b ε δ → ℝ) : Prop :=
  let R := lines ((ε + δ) % 2) (contents α β ε δ) v
  ∀ I, LineMotion R.d R.x I → OrientedRetainedSeries e X μ h23 α β ε δ R.d R.x I

theorem ZeroBlockSeries.oriented (L : ZeroBlockSeries e X μ h23 α β ε δ v) :
    OrientedZeroSeries e X μ h23 α β ε δ v :=
  fun I h ↦ .regular (L I h)

theorem OrientedZeroSeries.minimal (ha : Antitone α) (hb : Antitone β)
    (he : ε ≤ 1) (hd : δ ≤ 1) (L : OrientedZeroSeries e X μ h23 α β ε δ v) :
    MinimalInduction e X μ h23 α β ε δ v := by
  intro I M
  exact (L I M).realization ha hb he hd
    (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2))) M.nonempty

end ClassicalFPP.SectionSeven
