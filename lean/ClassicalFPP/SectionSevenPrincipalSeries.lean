import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionSevenRationalLine
import ClassicalFPP.SectionSevenLineTensor
import ClassicalFPP.SectionSevenWholePosition
import ClassicalFPP.SectionSevenCases

/-! The minimal principal series when the zero block is the
whole group. The identification at zero is an isomorphism
of algebraic Harish--Chandra modules. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)
  {μ ν : CompactType A₀} {χ : Dual ℂ D.h}

local notation "A" => ℂ ⊗[ℝ] A₀

open ClassicalFPP.SectionSix

variable {X : HC.{0} ρP.pair}
  {a b ε δ c d : ℕ} {α : Weight a} {β : Weight b}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}
  {x : Fin c → ℝ} {I : Finset (Fin c)} {v : FullIndex a b ε δ → ℝ}

/-- The ordinary principal series, the irreducible constituent at
zero and the compact tensor defined by Clifford multiplication. -/
inductive SpinPrincipalSeries (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (X : HC.{0} ρP.pair) (μ : CompactType A₀) (α : Weight a) (β : Weight b)
    (ε δ d : ℕ) (x : Fin c → ℝ) (I : Finset (Fin c)) : Prop where
  | mk {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
      [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
      (S J : Ray → Representations.{0} P.pairCoordinates)
      (κ : K →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))
      (F : Family P κ S J μ) (f : (J origin).V ≃ₗ[ℂ] X.obj.V)
      (hf : (J origin).Intertwines (ABPTV.inCoordinates ρP X) f.toLinearMap)
      (symmetry : Inner P ∨ (d = 0 ∧ c % 2 = 1 ∧ Nonempty (SplitData x I P κ S J μ)))
      {allowed : CompactType A₀ → Prop}
      (tensor : LineTensor e α β ε δ allowed)
      (test : RationalLineTest d I (restriction F.action) (typeAt κ μ) κ allowed)
      (ops : ∀ ν, allowed ν → Nonempty (Intertwiners x I (typeAt κ ν)
        (fun t ↦ compactAt κ (J t)) (LineFactor d x I) (fun _ _ _ ↦ False)))

/-- Ordinary induction at all the prescribed movements of the
zero block of the original group. -/
def WholeSeries (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (X : HC.{0} ρP.pair) (μ : CompactType A₀)
    (α : Weight a) (β : Weight b) (ε δ : ℕ) (v : FullIndex a b ε δ → ℝ) : Prop :=
  let R := lines ((ε + δ) % 2) (contents α β ε δ) v
  ∀ I, LineMotion R.d R.x I → SpinPrincipalSeries e X μ α β ε δ R.d R.x I

include C in
theorem SpinPrincipalSeries.realization (h23 : ABPTV.Theorem23Statement P)
    (he : ε ≤ 1) (hd : δ ≤ 1) (ha : Antitone α) (hb : Antitone β)
    (hz : ∀ i, contents α β ε δ i = 0)
    (hdom : ∀ ν w z, D.IsHighestWeight ν (shiftedRows e w z) →
      RowChamber ε (spinCoordinate w) ∧ RowChamber δ (spinCoordinate z))
    (L : SpinPrincipalSeries e X μ α β ε δ d x I) :
    LineRealization e X μ h23 α β ε δ d x I := by
  cases L with
  | mk S J κ F f hf symmetry tensor test ops =>
    have hsep : SeparatingPointFamily fun p : A₀ →ₐ[ℝ] ℝ ↦ complexPoint A₀ p := by
      intro a b h
      apply F.separates
      intro k
      obtain ⟨p,hp⟩ := F.points k
      change (κ k).ofConv a = (κ k).ofConv b
      rw [hp]
      exact h p
    refine .mk P S J κ μ F _ ?_ (test.toLineTest κ F.separates F.continuous) ops ?_
    · rcases symmetry with hi | ⟨hd₀,hc,hs⟩
      · exact Or.inl hi
      exact Or.inr ⟨hd₀,hc,whole_origin F.real hsep f hf,hs⟩
    intro ν hν _
    obtain ⟨w,z,hrows,hwt⟩ := tensor.rows C he hd ha hb hz (hdom ν) hν
    refine ⟨w,z,hrows,.ordinary (whole_position C F.real hsep f hf ?_)⟩
    rwa [show spinRows e α β + (shiftedRows e w z - spinRows e α β) =
      shiftedRows e w z by abel]

include C in
theorem WholeSeries.minimal (h23 : ABPTV.Theorem23Statement P)
    (he : ε ≤ 1) (hd : δ ≤ 1) (ha : Antitone α) (hb : Antitone β)
    (hz : ∀ i, contents α β ε δ i = 0)
    (hdom : ∀ ν w z, D.IsHighestWeight ν (shiftedRows e w z) →
      RowChamber ε (spinCoordinate w) ∧ RowChamber δ (spinCoordinate z))
    (L : WholeSeries e X μ α β ε δ v) :
    MinimalInduction e X μ h23 α β ε δ v := by
  intro I M
  exact (L I M).realization C h23 he hd ha hb hz hdom

end ClassicalFPP.SectionSeven
