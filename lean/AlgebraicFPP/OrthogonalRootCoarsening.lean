import AlgebraicFPP.CompactRowCoarsening
import AlgebraicFPP.CompactRootCoarsening
import AlgebraicFPP.OrthogonalCoarsening
import AlgebraicFPP.OrthogonalPlaneCartan
import ClassicalFPP.SectionSixRestrictedRootSets

/-! Coarsening in the oriented compact coordinates by an arbitrary
odd, weakly increasing real function. -/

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

theorem oriented_restricted_root_range (hε : ε ≤ 1) (hδ : δ ≤ 1) :
    Set.range C.root = compactRowCoordinateRoots
      (Fin ((ε + δ) % 2) ⊕ (Fin ε × Fin δ)) (e₀) := by
  rw [PlaneSigns.coordinate_roots]
  exact signature_original_restricted_root_range P hθ D Q C hD hε hδ

theorem signature_coarsening (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (f : ℝ → ℝ) (hm : Monotone f) (ho : ∀ x, f (-x) = -f x)
    (hz : ∃ i, f ((e₀) i C.compactGrading).re ≠ 0) :
    ∃ y : C.Weight, C.Dominant (fun _ ↦ True) y ∧ y ≠ 0 ∧
      (∀ i, ((e₀) i (C.projectedParameterCompactGrading y)).re = f ((e₀) i C.compactGrading).re) ∧
      ∀ α : Q.C.h.root, 0 ≤ (C.root α C.compactGrading).re →
        0 ≤ (C.root α (C.projectedParameterCompactGrading y)).re :=
  compact_row_coarsening C (e₀)
    (oriented_restricted_root_range P hθ D Q C hD s hε hδ) f hm ho hz

end ClassicalFPP.SectionSix
