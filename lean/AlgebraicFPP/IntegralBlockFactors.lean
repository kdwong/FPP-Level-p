import AlgebraicFPP.IntegralCoveredTransfer
import AlgebraicFPP.IntegralSeries
import AlgebraicFPP.OrthogonalTailBlocks
import AlgebraicFPP.UnitaryBlockSpectrum

/-! Integral unitary blocks and the independent signs on real lines. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSix
open SectionThree IntegralDatum

variable {a b ε δ : ℕ} {A₀ g₀ B : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {C : BottomLayerCartan D Q}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}
  {f : Basis (FullIndex a b ε δ) ℂ (Dual ℂ Q.C.h)}
  {α : Weight a} {β : Weight b} {X : HC.{0} ρP.pair} {μ : CompactType A₀}

local notation "c" => integralContents α β ε δ
local notation "r₀" => smallRow β (zeroLength α) ε δ

variable {h23 : ABPTV.Theorem23Statement P} {v : FullIndex a b ε δ → ℝ}

/-- Associate a fundamental unitary factor to each positive content,
comparing the full multiset of differences in that block. -/
def PositiveBlockFactors (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (X : HC.{0} ρP.pair) (μ : CompactType A₀) (h23 : ABPTV.Theorem23Statement P)
    (α : Weight a) (β : Weight b) (ε δ : ℕ) (v : FullIndex a b ε δ → ℝ) : Prop :=
  ∀ i, 0 < integralContents α β ε δ i →
    ∃ (T : PositiveChain α β ε δ v) (k : Fin T.d.length),
      integralContents α β ε δ i = (T.d.block k).content - T.s ∧
      BlockSpectrum (integralContents α β ε δ) v (T.d.block k) T.s ∧
      T.Covered e X μ h23

theorem PositiveBlockFactors.chains (h : PositiveBlockFactors e X μ h23 α β ε δ v) :
    ∀ i, 0 < (c) i →
      ∃ T : PositiveChain α β ε δ v, T.Contains i ∧ T.Covered e X μ h23 := by
  intro i hi
  obtain ⟨T,k,hc,hb,loc⟩ := h i hi
  exact ⟨T,⟨⟨k,hc⟩,k,hb.entry i hc⟩,loc⟩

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

variable (hα : Antitone α) (hβ : Antitone β) (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)

def Exponents.signs {n : ℕ} {w₁ : Weight n} (ν : Exponents w₁ δ)
    (o : Finset (Fin (2 * n + δ - 2 * planeRank w₁))) (ho : o.card = oddLineCount w₁) :
    Exponents w₁ δ := {ν with odd := o, count := ho}

/-- Ordinary correspondence at specified nonnegative exponents.
The signs of the real lines must come from the inducing character.
No prescribed order of equal labels is required. -/
def OrdinarySigns (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (X : HC.{0} ρP.pair) (μ : CompactType A₀) (h23 : ABPTV.Theorem23Statement P)
    (hβ : Antitone β) (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
    (v : FullIndex a b ε δ → ℝ) : Prop :=
  ∀ ν : Exponents (r₀) δ, RetainedSpectrum α β ε δ (retainedDatum hβ hdim ν) v →
    (∃ I, (retainedDatum hβ hdim ν).Admissible I) →
    ∃ o ho, (retainedDatum hβ hdim (ν.signs o ho)).OrdinarySeries e X μ h23 α β ε δ

/-- A positive even compact remainder contributes one zero at content
zero. In all other cases there is no additional requirement. -/
def CompactZero (α : Weight a) (β : Weight b) (ε δ : ℕ)
    (v : FullIndex a b ε δ → ℝ) : Prop :=
  ε = δ → 2 * retainedRank β (zeroLength α) ε δ + δ < 2 * zeroLength α + ε →
    ∃ j, integralContents α β ε δ j = 0 ∧ v j = 0

include hα hε hδ in
theorem OrdinarySigns.of_symmetry
    (h : SymmetricDifferences (c) (fun i ↦ v i - (c) i))
    (hz : CompactZero α β ε δ v) (ho : OrdinarySigns e X μ h23 hβ hdim v) :
    ∃ ν : Exponents (r₀) δ,
      let R := retainedDatum hβ hdim ν
      ((∃ I, R.Admissible I) → R.OrdinarySeries e X μ h23 α β ε δ) ∧
      RetainedSpectrum α β ε δ R v := by
  obtain ⟨ν,hs⟩ := retained_spectrum_of_symmetry hα hβ hdim hε hδ v h hz
  by_cases hm : ∃ I, (retainedDatum hβ hdim ν).Admissible I
  · obtain ⟨o,hcard,hord⟩ := ho ν hs hm
    exact ⟨ν.signs o hcard,fun _ ↦ hord,hs⟩
  exact ⟨ν,fun hm' ↦ (hm hm').elim,hs⟩

include hα hε hδ in
theorem PositiveBlockFactors.ordinary
    (h : PositiveBlockFactors e X μ h23 α β ε δ v)
    (hz : CompactZero α β ε δ v) (ho : OrdinarySigns e X μ h23 hβ hdim v) :
    ∃ ν : Exponents (r₀) δ,
      let R := retainedDatum hβ hdim ν
      ((∃ I, R.Admissible I) → R.OrdinarySeries e X μ h23 α β ε δ) ∧
      RetainedSpectrum α β ε δ R v :=
  OrdinarySigns.of_symmetry hα hβ hε hδ hdim h.symmetric hz ho

end ClassicalFPP.SectionSix
