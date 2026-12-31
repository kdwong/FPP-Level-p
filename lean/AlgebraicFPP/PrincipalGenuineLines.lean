import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneGenuineImages
import AlgebraicFPP.PrincipalWholeProjection
import AlgebraicFPP.PrincipalAfterProjection

/-! The genuine images in both cases of Lemma 7.1. -/
set_option Elab.async false
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 990000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open SectionSeven SectionFour CompactFactor

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "B₀" => Basis.ofEquivFun
  (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))

variable (order : ε ≤ δ) (hδ : δ ≤ 1)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  (R : SpinTorus D (Basis.ofEquivFun (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)))
  (J : PositiveCartan (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
local notation "r" => ABPTV.ambientPresentation P ha


variable (K : ABPTV.CompactRealization A₀) [PreconnectedSpace K.K]


include hpos order hδ in
theorem principal_genuine_lines [ρP : P.pairCoordinates.Presentation]
    (hp : HasSignatureAction P) (hN : D.HasKillingNorm)
    (laws : SplitOrdinaryCorrespondence) (ints : FinePrincipalIntegrals) :
    HasGenuineLineImages P hθ D hD R K := by
  intro B _ _ Q _ C X μ H Λ hX hH ho hχ hng hout s α β hα hβ hg hμ hd hm
  have he := order.trans hδ
  unfold SpinProjectionImages
  dsimp only
  by_cases hz : ∀ i, SectionSeven.contents α β ε δ i = 0
  · rw [if_pos hz]
    exact principal_whole_projection P hθ D Q C hD K hpos s hp hN R he hδ hα hβ
      ((ABPTV.inCoordinates_simple ρP X).mpr hX) ho.1 hμ Λ hχ hz laws ints
  rw [if_neg hz, if_pos hm]
  exact principal_after_projection P hθ D Q C hD K s hp he hδ hα hβ Λ hχ hz laws ints

#print axioms principal_genuine_lines
end ClassicalFPP.SectionSix
