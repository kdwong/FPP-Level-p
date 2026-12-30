import AlgebraicFPP.OrthogonalLevelCard
import AlgebraicFPP.OrthogonalRealEntries
import AlgebraicFPP.OrthogonalPlaneCartan
import AlgebraicFPP.OrientedUnitaryLevel

/-! The real paired summand of grades one and minus one in the
compactly graded orthogonal algebra. -/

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

local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "opp" => orthogonalCompactOpposite (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "Ix" => Fin a ⊕ Fin b
local notation "dC" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "d₀" => (dC) (fun i ↦ (basis₀) i C.compactGrading)
local notation "X₀" => Q.grading.val

local notation "S₁" => intervalSupport (d₀)
local notation "L₁" => block (φ) (S₁) (X₀)
local notation "L₂" => block (φ) (S₁)ᶜ (X₀)
local notation "ho" => orthogonalCompactOpposite_involutive (Fin ε) (Fin a) (Fin δ) (Fin b)

private theorem interval_opposite {x y : ℂ} (h : y = -x) :
    y = 1 ∨ y = -1 ↔ x = 1 ∨ x = -1 := by
  rw [h]
  exact (or_congr neg_eq_iff_eq_neg neg_inj).trans or_comm

theorem signature_interval_opposite (i : Idx) :
    (opp) i ∈ S₁ ↔ i ∈ S₁ := by
  change (d₀) ((opp) i) = 1 ∨ (d₀) ((opp) i) = -1 ↔ (d₀) i = 1 ∨ (d₀) i = -1
  exact interval_opposite (signatureCartanDiagonalCoordinate_opposite _ i)

/-- Both subgroups in the cut are stable under the original real form. -/
def signatureIntervalCut : OrthogonalCut Q (φ) (S₁) where
  involutive := ho
  card := proper_card Q (φ) (ho) (d₀) (signatureCartanDiagonalCoordinate_opposite _)
    (signature_paired_grading P hθ D Q C hD)
  opposite := signature_interval_opposite P hθ D Q C hD
  color := orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)
  theta X := by
    rw [hθ]
    exact signaturePairedComplexificationEquiv_theta _ _ _ _ X
  eigenvalue := d₀
  diagonal := signature_paired_grading P hθ D Q C hD
  separate i j h := by
    change (d₀) i = 1 ∨ (d₀) i = -1 ↔ (d₀) j = 1 ∨ (d₀) j = -1
    rw [h]
  real_left := signature_supported_real (Fin ε) (Fin a) (Fin δ) (Fin b)
    (signature_interval_opposite P hθ D Q C hD)
  real_right := signature_supported_real (Fin ε) (Fin a) (Fin δ) (Fin b)
    (fun i ↦ not_congr (signature_interval_opposite P hθ D Q C hD i))

end ClassicalFPP.SectionSix
