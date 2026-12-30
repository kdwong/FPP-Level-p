import AlgebraicFPP.OrientedPlaneIndex
import ClassicalFPP.SectionSixRealCompactCartan
import ClassicalFPP.CompactChamberHalfSum

/-! The compact Cartan and the grading in the paired coordinates. -/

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

theorem signature_compact_diagonal (Y : D.h) :
    ((φ) Y.val.val).val = Matrix.diagonal ((dC) (fun i ↦ (basis₀) i Y)) := by
  have h : (fun i ↦ (basis₀) i Y) = (coords) Y := by
    funext i
    rw [signatureChosenCompactDualBasis_apply]
    rfl
  rw [h]
  exact signatureChosenCompactCartanEquiv_matrix (Fin ε) (Fin a) (Fin δ) (Fin b)
    P hθ D hD Y

private theorem grading_ambient :
    Q.grading.val = C.compactGrading.val.val :=
  (congrArg Subtype.val C.grading_eq).symm.trans (C.include_eq C.compactGrading)

theorem signature_paired_grading : ((φ) (X₀)).val = Matrix.diagonal (d₀) := by
  rw [grading_ambient P D Q C]
  exact signature_compact_diagonal P hθ D hD C.compactGrading

theorem signature_basis_grading_real (i : Ix) : ((basis₀) i C.compactGrading).im = 0 := by
  obtain ⟨Y,hY⟩ := Q.imaginary_compact
  rw [signatureChosenCompactDualBasis_apply]
  exact signature_compact_coordinates_real_of_pure_imaginary (Fin ε) (Fin a) (Fin δ) (Fin b)
    P hθ D hD C.compactGrading Y.val ((grading_ambient P D Q C).symm.trans hY) i

theorem signature_oriented_grading_real (i : Ix) : ((e₀) i C.compactGrading).im = 0 := by
  have hr := signature_basis_grading_real P hθ D Q C hD i
  rw [PlaneSigns.apply]
  cases i with
  | inl i =>
    cases hf : s.top.flip i <;>
      simp [PlaneSigns.units,RowSigns.unit,hf,Units.smul_def,hr]
  | inr i =>
    cases hf : s.bottom.flip i <;>
      simp [PlaneSigns.units,RowSigns.unit,hf,Units.smul_def,hr]

end ClassicalFPP.SectionSix
