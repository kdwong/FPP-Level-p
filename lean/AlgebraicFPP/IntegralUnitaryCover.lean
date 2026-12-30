import AlgebraicFPP.IntegralCoveredTransfer
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.CoverPlanes
import AlgebraicFPP.IntervalProjection
import AlgebraicFPP.UnitaryProjection
import AlgebraicFPP.OrientedBottom

/-! Integral bottom-layer transfer through the covering of the interval Levi. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 530000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
open SectionSeven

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

open SectionThree SectionFour SectionFive

variable {α : SectionSix.Weight a} {β : SectionSix.Weight b} {v : FullIndex a b ε δ → ℝ}
  {A₂ g₂ : Type} [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g₂] [LieAlgebra ℂ g₂]
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation] {γ₂ : PairConjugation P₂} {W : Representations.{0} P₂}
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (I : ABPTV.BottomLayerInput C X) (hμ : I.lowestType = μ) (h23 : ABPTV.Theorem23Statement P)
  (real₂ : CompactRealization γ₂) (irr : W.IsIrreducible)
  (hα : Antitone α) (hβ : Antitone β)

include hμ real₂ irr hα hβ in
omit [Subsingleton (Fin ε)] [Subsingleton (Fin δ)] in
theorem SectionSix.PositiveChain.covered_interval (T : PositiveChain α β ε δ v)
    (hη : I.weight = integralRows (e₀) α β) (real₁ : CompactRealization T.F.conjugation)
    (L : LeviCover (Q.leviPairConjugation C.realAdjoint)
      T.F.conjugation γ₂ (I.selectedLevi h23).inducing (T.F.representation T.d) W)
    (h₁ : ∀ e : ℂ ⊗[ℝ] T.A, e * e = e → e = 0 ∨ e = 1)
    (h₂ : ∀ e : ℂ ⊗[ℝ] A₂, e * e = e → e = 0 ∨ e = 1)
    (i₁ : Function.Injective T.pair.inclusion) (i₂ : Function.Injective P₂.inclusion)
    (U : PositiveInterval α β ε δ 0 T.rows.top T.rows.bottom)
    (hg : ∀ i, ((e₀) i C.compactGrading).re = Sum.elim U.x U.y i)
    (hL : LiePlaneFactors C L.map.lie (e₀) T.rows.top T.rows.bottom)
    (hw : ∀ {σ : CompactType A₂} {ξ} (S : ExteriorCartan C L.map.coordinates σ ξ),
      (∀ Y, S.lift Y = L.compactLift C h₁ h₂ i₁ i₂ Y) →
        S.UnitaryWeights T.F (e₀) T.rows.top T.rows.bottom
          (planeDeterminant (e₀) T.rows.top T.rows.bottom (U.character T.rows.shift))) :
    T.Covered (e₀) X μ h23 := by
  let Z := I.selectedLevi h23
  let κ := planeDeterminant (e₀) T.rows.top T.rows.bottom (U.character T.rows.shift)
  have hp : FirstProjection (A₁ := T.A) (A₂ := A₂) C (L.compactLift C h₁ h₂ i₁ i₂)
      Z.lowestWeight
      (orthogonalUnitaryWeight (e₀) T.rows.top T.rows.bottom T.d.lowestWeight + κ) := by
    refine selected_interval_projection P hθ D Q C hD s I h23 U hα hβ T.rows.top_site
      T.rows.bottom_site ?_ ?_ hg (L.planes C h₁ h₂ i₁ i₂ hL)
    · intro i
      simp only [hη,integralRows, signedRows, realCoordinateWeightMap_coefficients,
        Sum.elim_inl, Int.cast_natCast,add_zero]
    intro i
    simp only [hη,integralRows, signedRows, realCoordinateWeightMap_coefficients,
      Sum.elim_inr, Int.cast_natCast,add_zero]
  obtain ⟨σ,occ,S,hs⟩ := L.exterior C h₁ h₂ i₁ i₂ real₁ real₂
    Z.lowestType Z.lowest.1 Z.lowest.2.1 hp
  have htype := hw S hs
  refine ⟨real₁,?_⟩
  intro u i j ht ho
  have h₀ := htype T.d.lowestWeight T.valid.2.2.2.2.2.2
  have hτ := htype (T.d.lowestWeight.shift u i j) ht
  obtain ⟨_,hb,_⟩ := T.normalized.2.1
  have h := ExteriorCartan.covered_position (h23 := h23) I hμ hη real₁ real₂ irr occ L S h₀ hτ hb ho
  rwa [add_sub_add_right_eq_sub,T.rows.unitary_shift] at h

end ClassicalFPP
