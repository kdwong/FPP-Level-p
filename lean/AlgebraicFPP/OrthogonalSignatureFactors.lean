import AlgebraicFPP.UnitarySummandInputs
import AlgebraicFPP.OrthogonalGradesFromInputs

/-! The positive unitary factors for both orthogonal weight lattices. -/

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

open SectionFour SectionSeven
variable {α : Weight a} {β : Weight b}
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)
local notation "e₁" => s.fullBasis (signatureOriginalFullCartanDualBasis (Fin ε)
  (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
local notation "v₁" => (fun i ↦ ((e₁).repr (C.fineParameter I h23) i).re)


open SectionThree

open LieModule

theorem integral_factors_of_inputs [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
    (K : ABPTV.CompactRealization A₀) (hp : HasSignatureAction P)
    (hu : UnitarySummandInputs)
    {J : PositiveCartan (𝔤)} (Λ : J.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hα : Antitone α) (hβ : Antitone β)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (hμ : I.lowestType = μ) (hH : ABPTV.IsHermitian ρP X)
    (hw : I.weight = integralRows (e₀) α β)
    (hg : ∀ i, ((e₀) i C.compactGrading).re = integralContents α β ε δ (.inl i)) :
    SectionSix.PositiveBlockFactors (e₀) X μ h23 α β ε δ (v₁) := by
  have h := realized_grades_of_inputs P hθ D Q C hD s (t := 0) I h23 K hp hu Λ hχ
    hε hδ hα hβ hpos hμ hH (by
      intro i
      rw [hw]
      simp only [integralRows, signedRows, realCoordinateWeightMap_coefficients,
        Sum.elim_inl, Int.cast_natCast, add_zero]) (by
      intro i
      rw [hw]
      simp only [integralRows, signedRows, realCoordinateWeightMap_coefficients,
        Sum.elim_inr, Int.cast_natCast, add_zero]) hg
  rw [hw] at h
  exact h.integral hα hβ

theorem spin_factors_of_inputs [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
    (K : ABPTV.CompactRealization A₀) (hp : HasSignatureAction P)
    (hu : UnitarySummandInputs)
    {J : PositiveCartan (𝔤)} (Λ : J.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hα : Antitone α) (hβ : Antitone β)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (hμ : I.lowestType = μ) (hH : ABPTV.IsHermitian ρP X)
    (hw : I.weight = spinRows (e₀) α β)
    (hg : ∀ i, ((e₀) i C.compactGrading).re = SectionSeven.contents α β ε δ (.inl i)) :
    SectionSeven.PositiveBlockFactors (e₀) X μ h23 α β ε δ (v₁) := by
  have h := realized_grades_of_inputs P hθ D Q C hD s (t := (1 / 2)) I h23 K hp hu Λ hχ
    hε hδ hα hβ hpos hμ hH (by
      intro i
      rw [hw]
      simp only [spinRows, shiftedRows, realCoordinateWeightMap_coefficients,
        Sum.elim_inl, Int.cast_natCast]) (by
      intro i
      rw [hw]
      simp only [spinRows, shiftedRows, realCoordinateWeightMap_coefficients,
        Sum.elim_inr, Int.cast_natCast]) hg
  rw [hw] at h
  exact h.spin hα hβ

end ClassicalFPP.SectionSix
