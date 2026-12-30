import AlgebraicFPP.SpinInduction
import AlgebraicFPP.SpinZeroMotion

/-! The two spin inducing cases using the central character of the Hermitian module. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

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

open ClassicalFPP.SectionThree

local notation "B₀" => Basis.ofEquivFun
  (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)

variable (order : ε ≤ δ) (hδ : δ ≤ 1)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)

/-- The first-level conclusion for the original spin inducing series.
The Cartan criterion for arbitrary irreducible modules is unnecessary
here, since the given Hermitian form determines the required central
character identity. -/
theorem indefinite_of_inducingSeries_of_real_character (Λ : Q.C.DominantRealParameter)
    (R : SpinTorus D (B₀)) (hg : R.Genuine X)
    (hor : OrientedHighest (basis₀) ε δ μ)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hgood : ∀ {B' : Type} [CommRing B'] [HopfAlgebra ℂ B']
      (Q' : ProperThetaStableParabolic P B') [Q'.ambientPair.Presentation], GoodRangeInductionIrreducibilityStatement Q')
    (families : InducingSeries P hθ D Q C hD order hδ hpos hX hlow Λ)
    (hno : ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X) (hout : Λ.OutsideFPP) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  obtain ⟨α, β, hα, hβ, hμ⟩ :=
    oriented_genuine_rows P hθ D hD C (order.trans hδ) hδ hpos R hg hlow.1 hor
  have rule := standardSpinVectorRule P hθ D hD (order.trans hδ) hδ hpos C.ambientPoints C.ambientConnected
  have hr : RealRows (basis₀) := signature_real_rows P hθ D hD
  have h := families hα hβ hμ
  by_cases hz : ∀ i, contents α β ε δ i = 0
  · rw [if_pos hz] at h
    exact apply_whole (e := basis₀) (X := X) (h23 := ABPTV.theorem23 P)
      hr rule hα hβ hμ hlow H hH
      (whole_minimal_induction P hθ D hD C (ABPTV.theorem23 P) (order.trans hδ) hδ hpos hα hβ hz h)
      (whole_motion_of_real_character P hθ D Q C hD hα hβ H hH Λ hχ hz hout (order.trans hδ) hδ hX)
  rw [if_neg hz] at h
  obtain ⟨hdom, hgrade, hs, ho, hp, hres⟩ := h
  let I := spinBottomInput P hθ D Q C hD (order.trans hδ) hδ hpos hα hβ hdom hgrade X μ hX hlow hμ
  obtain ⟨hm, he⟩ := ResidualSeries.inductions C hα hβ (order.trans hδ) hδ hres
  exact apply_selected (e := basis₀) (X := X) (h23 := ABPTV.theorem23 P)
    hr rule hα hβ hμ hlow H hH order hδ hp hm he
    (selected_constraints P hθ D Q C hD I (ABPTV.theorem23 P) (order.trans hδ) hδ hgrade H hH Λ hχ
      hs hgood ho hno hout)

end ClassicalFPP.SectionSeven
