import AlgebraicFPP.DominantRowGrading
import AlgebraicFPP.OrthogonalRootCoarsening
import AlgebraicFPP.OrientedBottom
import ClassicalFPP.SectionSixBottomInput

/-! The compact grading attached to a dominant projected weight on a signature Cartan. -/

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

open private grading_metric grading_orthogonality from ClassicalFPP.SectionSixBottomInput

/-- A nonzero dominant weight in oriented plane coordinates determines
a proper parabolic whose grading has exactly the given coordinates. -/
theorem signature_content_grading (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (c : Ix → ℝ) (hz : ∃ i, c i ≠ 0)
    (hd : C.Dominant (fun _ ↦ True) (realCoordinateWeightMap (e₀) c)) :
    ∃ (y : C.Weight) (hy : C.Dominant (fun _ ↦ True) y) (hny : y ≠ 0),
      ∀ i, ((e₀) i (C.atWeight y hy hny).compactGrading).re = c i := by
  refine compact_row_grading C (e₀)
    (oriented_restricted_root_range P hθ D Q C hD s hε hδ) c hz hd ?_
  intro T hT x
  rw [s.weightMap]
  exact (grading_metric (E := Fin ((ε + δ) % 2) ⊕ (Fin ε × Fin δ))
    (basis₀) D.weightForm D.symmetric D.positive
    (signature_compact_weightForm_diagonal_eq P hθ D Q C hD hε hδ)
    (fun h i j hij ↦ signature_compact_weightForm_off_diagonal P hθ D Q C hD hε hδ
      (grading_orthogonality hε hδ h i j hij) i j hij)
    T _ (s.grading (basis₀) T c hT) (C.root x)
    ((signature_original_restricted_root_range P hθ D Q C hD hε hδ).le
      (Set.mem_range_self x))).mp

end ClassicalFPP.SectionSix
