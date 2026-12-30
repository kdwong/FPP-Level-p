import ClassicalFPP.SectionEightChainTransfer

/-! Application of spectral separation to the folded parameter. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open CategoryTheory Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open ABPTV SectionFive RationalComodule

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P} {n : ℕ}
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {X : Langlands.HarishChandra.HC.{0} ρP.pair} {μ : CompactType A₀}
  {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}
  {d δ r : ℕ} {t ε : ℤ}

namespace StarCoordinates
variable (C : StarCoordinates D n)

/-- Each noncontracted occurrence belongs to a positive unitary chain
in the selected Levi product. -/
def UnitChains (X : Langlands.HarishChandra.HC.{0} ρP.pair) (μ : CompactType A₀)
    (L : Longest (Sites.ofWeight m hm hp) d t) (v : Fin n → ℝ) : Prop :=
  ∀ i, 0 < Longest.height (Sites.ofWeight m hm hp) d i → ∃ T : PositiveChain (Sites.ofWeight m hm hp) d v,
    T.Contains i ∧ T.Placed C X μ

variable [Nontrivial (Fin n)] {v : Fin n → ℝ}
  (L : Longest (Sites.ofWeight m hm hp) d t)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
  (H : ABPTV.InvariantHermitianForm (P := P) ρP X) (hH : H.Nondegenerate)
  (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρP X).coaction μ) (hμ : D.IsHighestWeight μ (C.weight m))
  (ch : C.UnitChains X μ L v)
  (hno : ¬ IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X))

include hA hconn hH hlow hμ ch hno in
theorem ordinary_bound (ℓ h : ℝ) (gap : AbsoluteSpectralGap (Set.range fun i ↦ |v i|) ℓ h)
    (low : ∀ j, |v (L.index j)| ≤ ℓ) :
    SectionSix.IntegralDatum.PositiveBounds (Longest.height (Sites.ofWeight m hm hp) d) v ℓ h := by
  intro i hi
  obtain ⟨T,hit,pos⟩ := ch i hi
  exact T.ordinary L (T.obstructed C L hA hconn H hH hlow hμ pos hno) gap low i hi hit

include hA hconn hH hlow hμ ch hno in
theorem terminal_steps (positive : ∀ i, 0 < Longest.height (Sites.ofWeight m hm hp) d i) :
    SectionSix.IntegralDatum.UnitSteps v := by
  intro i
  obtain ⟨T,hit,pos⟩ := ch i (positive i)
  exact T.steps L (T.obstructed C L hA hconn H hH hlow hμ pos hno) positive i hit

end StarCoordinates
end ClassicalFPP.SectionEight
