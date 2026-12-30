import AlgebraicFPP.OrthogonalRefinement
import AlgebraicFPP.OrthogonalPairedCut
import AlgebraicFPP.OrthogonalRefinedAxes
/-! The orthogonal grading retains its complementary summand
when the selected unitary block is refined by contents. -/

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

variable {p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  {R : GradedRows α β ε δ t z p q}
local notation "F₁" => PairedLevel (opp) (S₁) (d₀) (1 : ℂ) (s.unitaryAxis R)
local notation "hdiag" => signature_paired_grading P hθ D Q C hD

variable {B' : Type} [CommRing B'] [HopfAlgebra ℂ B']
  (Q' : ProperThetaStableParabolic P B') [Q'.ambientPair.Presentation] (C' : BottomLayerCartan D Q')
  (U : PositiveInterval α β ε δ t R.top R.bottom)
local notation "d₁" => (dC) (fun i ↦ (basis₀) i C'.compactGrading)

def signatureRefinedCut
    (ht : ∀ i, ((e₀) i C.compactGrading).re = Sum.elim U.x U.y i)
    (hv : ∀ i, ((e₀) i C'.compactGrading).re =
      intervalRefinement U.lower U.upper (compactPlaneContent α β ε δ t i)) :
    OrthogonalRefinement Q Q' (φ) (S₁) := by
  have hr := signature_oriented_grading_real P hθ D Q C hD s
  have hr' := signature_oriented_grading_real P hθ D Q' C' hD s
  have hc := s.real_diagonal (basis₀) C.compactGrading hr
  have hc' := s.real_diagonal (basis₀) C'.compactGrading hr'
  refine (signatureIntervalCut P hθ D Q C hD).refineDiagonal Q' (d₁)
    (signature_paired_grading P hθ D Q' C' hD) ?_ ?_
  · intro i j h
    change (d₀) i = (d₀) j
    have he := refined_axis_coarsening s (basis₀) C.compactGrading C'.compactGrading
      (R := R) U ht hv
    exact Complex.ext (by rw [← he i,← he j,h]) ((hc i).trans (hc j).symm)
  intro i j hi h
  exact Complex.ext (refined_axis_complement s (basis₀) C.compactGrading C'.compactGrading
    (R := R) U ht hv hr i j hi h) ((hc' i).trans (hc' j).symm)

end ClassicalFPP.SectionSix
