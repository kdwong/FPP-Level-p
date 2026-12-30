import AlgebraicFPP.OrthogonalLevelCard
import AlgebraicFPP.OrthogonalRealEntries
import AlgebraicFPP.OrthogonalPlaneCartan

/-! The zero eigenspace and its orthogonal complement are real summands of the grading centralizer. -/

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

local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "opp" => orthogonalCompactOpposite (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "dC" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "d₀" => (dC) (fun i ↦ (basis₀) i C.compactGrading)

local notation "ho" => orthogonalCompactOpposite_involutive (Fin ε) (Fin a) (Fin δ) (Fin b)

variable {J : Type} {j : J → OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)}

def signatureKernelCut (hz : ∀ i, (d₀) i = 0 ↔ i ∈ Set.range j) :
    OrthogonalCut Q (φ) (Set.range j) := by
  have h (i : Idx) : (opp) i ∈ Set.range j ↔ i ∈ Set.range j := by
    rw [← hz,← hz,signatureCartanDiagonalCoordinate_opposite,neg_eq_zero]
  exact
    { involutive := ho
      card := proper_card Q (φ) (ho) (d₀) (signatureCartanDiagonalCoordinate_opposite _)
        (signature_paired_grading P hθ D Q C hD)
      opposite := h
      color := orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)
      theta := fun X ↦ by
        rw [hθ]
        exact signaturePairedComplexificationEquiv_theta _ _ _ _ X
      eigenvalue := d₀
      diagonal := signature_paired_grading P hθ D Q C hD
      separate := fun i k he ↦ by rw [← hz i,← hz k,he]
      real_left := signature_supported_real (Fin ε) (Fin a) (Fin δ) (Fin b) h
      real_right := signature_supported_real (Fin ε) (Fin a) (Fin δ) (Fin b) (fun i ↦ not_congr (h i)) }

end ClassicalFPP.SectionSix
