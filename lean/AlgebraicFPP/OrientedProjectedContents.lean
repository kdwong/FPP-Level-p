import AlgebraicFPP.OrientedContentGrading
import AlgebraicFPP.IntegralSignatureCartan
import AlgebraicFPP.SpinContents

/-! Existence of the content parabolic on both lattices of orthogonal weights. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)

variable (s : PlaneSigns a b ε δ)
local notation "e₀" => s.basis (basis₀)

local notation "Ix" => Fin a ⊕ Fin b

open SectionSeven

private theorem grading_of_content_dominant
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (c : FullIndex a b ε δ → ℝ)
    (hzero : ∀ z, c (.inr z) = 0) (hz : ¬ ∀ i, c i = 0)
    (hdom : C.Dominant (fun _ ↦ True) (realCoordinateWeightMap (e₀) (fun i ↦ c (.inl i)))) :
    ∃ (y : C.Weight) (hy : C.Dominant (fun _ ↦ True) y) (hny : y ≠ 0),
      ∀ i, ((e₀) i (C.atWeight y hy hny).compactGrading).re = c (.inl i) := by
  refine signature_content_grading P hθ D Q C hD s hε hδ _ ?_ hdom
  by_contra! h
  apply hz
  rintro (i|z)
  · exact h i
  · exact hzero z

variable {α : Weight a} {β : Weight b}

theorem integral_content_parabolic (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (hα : Antitone α) (hβ : Antitone β)
    (hdom : C.Dominant (fun _ ↦ True) (integralRows (e₀) α β + (2 : ℂ) • D.rho))
    (hz : ¬ ∀ i, integralContents α β ε δ i = 0) :
    ∃ (y : C.Weight) (hy : C.Dominant (fun _ ↦ True) y) (hny : y ≠ 0),
      ∀ i, ((e₀) i (C.atWeight y hy hny).compactGrading).re = integralContents α β ε δ (.inl i) := by
  have hp := (integral_cartan P hθ D Q C hD s hε hδ hpos hα hβ).projection hdom
  exact grading_of_content_dominant P hθ D Q C hD s hε hδ (integralContents α β ε δ)
    (fun _ ↦ rfl) hz hp.2.1

theorem spin_content_parabolic (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (hα : Antitone α) (hβ : Antitone β)
    (hdom : C.Dominant (fun _ ↦ True) (spinRows (e₀) α β + (2 : ℂ) • D.rho))
    (hz : ¬ ∀ i, contents α β ε δ i = 0) :
    ∃ (y : C.Weight) (hy : C.Dominant (fun _ ↦ True) y) (hny : y ≠ 0),
      ∀ i, ((e₀) i (C.atWeight y hy hny).compactGrading).re = contents α β ε δ (.inl i) := by
  refine grading_of_content_dominant P hθ D Q C hD s hε hδ (contents α β ε δ)
    (fun _ ↦ rfl) hz ?_
  have hp := oriented_lemma61 P hθ D Q C hD s hε hδ hpos (spinRows (e₀) α β) hα hβ
    (1 / 2) (by norm_num) (fun i ↦ by simp only [spinRows, shiftedRows,
      realCoordinateWeightMap_coefficients,Sum.elim_inl,Int.cast_natCast])
    (fun i ↦ by simp only [spinRows, shiftedRows,
      realCoordinateWeightMap_coefficients,Sum.elim_inr,Int.cast_natCast]) hdom
  exact hp.2.1

end ClassicalFPP.SectionSix
