import AlgebraicFPP.OrthogonalIntervalCharacter
import AlgebraicFPP.PositivePlaneTrace
import AlgebraicFPP.PlaneComponent

/-! The oriented axes in the full Cartan and the trace correction at a positive grade. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 530000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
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

local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD
local notation "e₁" => s.fullBasis (basis₁)


open PositivePlane
local notation "Ix" => Fin a ⊕ Fin b
variable {α : Weight a} {β : Weight b} {t : ℝ}
local notation "C₀" => compactPlaneContent α β ε δ t
local notation "C₂" => fullPlaneContent α β ε δ t

theorem signature_parameter_axis (ν : Dual ℂ Q.C.h) (i : Ix) :
    ν (C.includeCompact (planeAxes (e₀) i)) = (e₁).repr ν (.inl i) := by
  rw [← planeAxes_apply]
  apply congrArg ν
  apply (planeAxes (e₁)).repr.injective
  ext j
  rw [planeAxes_repr,planeAxes_repr,planeAxes_coordinate]
  cases j with
  | inl j =>
    rw [s.full_restrict (basis₁) (basis₀) C.includeCompact j
      (signature_full_dualBasis_restrict_plane (Fin ε) (Fin a) (Fin δ) (Fin b)
        P hθ D Q C hD j),planeAxes_coordinate]
    simp
  | inr j =>
    rw [s.full_extra (basis₁) C.includeCompact j
      (signature_full_dualBasis_restrict_unpaired (Fin ε) (Fin a) (Fin δ) (Fin b)
        P hθ D Q C hD j)]
    simp

theorem signature_full_grading (hg : ∀ i, ((e₀) i C.compactGrading).re = (C₀) i) :
    ∀ i, ((e₁) i Q.grading).re = (C₂) i := by
  intro i
  rw [← C.grading_eq]
  cases i with
  | inl i =>
    rw [s.full_restrict (basis₁) (basis₀) C.includeCompact i
      (signature_full_dualBasis_restrict_plane (Fin ε) (Fin a) (Fin δ) (Fin b)
        P hθ D Q C hD i) C.compactGrading]
    exact hg i
  | inr i =>
    rw [s.full_extra (basis₁) C.includeCompact i
      (signature_full_dualBasis_restrict_unpaired (Fin ε) (Fin a) (Fin δ) (Fin b)
        P hθ D Q C hD i) C.compactGrading]
    rfl

theorem signature_positive_rho (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hg : ∀ i, ((e₀) i C.compactGrading).re = (C₀) i)
    (i : Ix) (hi : 0 < (C₀) i) :
    ((e₁).repr Q.rhoU (.inl i)).re = (C₀) i - levelCentre α β ε δ t ((C₀) i) :=
  restore_centre α β ε δ t (e₁) (oriented_full_roots P hθ D Q C hD s hε hδ)
    (signature_full_grading P hθ D Q C hD s hg) hε hδ i hi

end ClassicalFPP.SectionSix
