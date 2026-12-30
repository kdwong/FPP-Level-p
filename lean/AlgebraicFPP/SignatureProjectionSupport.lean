import SharedGK.Modules.Basic
import AlgebraicFPP.OrientedShift
import ClassicalFPP.SectionSixOriginalCoordinateMetric
import ClassicalFPP.SectionSixRootGradingSign
import ClassicalFPP.SectionSevenResidualShift
import ClassicalFPP.ProjectedParameterParabolic

/-! Zero coordinates of the projected compact grading in the oriented orthogonal basis. -/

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

open SectionSeven

private theorem orthogonal_weight_coordinate {ι H : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup H] [Module ℂ H] [Module ℝ H] [IsScalarTower ℝ ℂ H]
    (e : Basis ι ℂ H) (B : LinearMap.BilinForm ℝ H)
    (ho : ∀ j i, j ≠ i → B (e j) (e i) = 0)
    (x : ι → ℝ) (i : ι) :
    B (realCoordinateWeightMap e x) (e i) = x i * B (e i) (e i) := by
  rw [realCoordinateWeightMap_sum,map_sum,LinearMap.sum_apply,Finset.sum_eq_single i]
  · rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  · intro j _ hji
    rw [map_smul,LinearMap.smul_apply,ho j i hji,smul_zero]
  simp

theorem signature_projection_support
    (s : PlaneSigns a b ε δ) (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hcase : (ε + δ) % 2 = 1 ∨ 3 ≤ a + b + ε * δ)
    (x : Fin a ⊕ Fin b → ℝ)
    (hg : C.compactGrading =
      C.projectedParameterCompactGrading (realCoordinateWeightMap (s.basis (basis₀)) x))
    (i : Fin a ⊕ Fin b) :
    s.basis (basis₀) i C.compactGrading = 0 ↔ x i = 0 := by
  have hr : C.IsRealWeight ((basis₀) i) := by
    rw [← realCoordinateWeightMap_single (basis₀) i]
    exact signature_isRealWeight_realCoordinateWeightMap
      (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD _
  have hi : ((basis₀) i C.compactGrading).im = 0 := by
    rw [signatureChosenCompactDualBasis_apply]
    exact compact_grading_real (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD Q C i
  have hh : ((basis₀) i C.compactGrading).re =
      flipBy s.flip x i * D.weightForm ((basis₀) i) ((basis₀) i) := by
    let w := realCoordinateWeightMap (s.basis (basis₀)) x
    refine (congrArg (fun H ↦ ((basis₀) i H).re) hg).trans ?_
    refine (C.projectedParameterCompactGrading_weightForm w ((basis₀) i) hr).symm.trans ?_
    refine (congrArg (fun μ : C.Weight ↦ D.weightForm μ ((basis₀) i))
      (s.weightMap (basis₀) x)).trans ?_
    exact orthogonal_weight_coordinate (basis₀) D.weightForm
      (signature_compact_weightForm_off_diagonal P hθ D Q C hD hε hδ hcase) (flipBy s.flip x) i
  have hp := D.positive _ ((basis₀).ne_zero i)
  rw [s.apply,Units.smul_def,smul_eq_mul,mul_eq_zero,or_iff_right (Units.ne_zero _),
    Complex.ext_iff,Complex.zero_re,Complex.zero_im,hi,eq_self,and_true,hh,mul_eq_zero,
    or_iff_left hp.ne']
  unfold flipBy
  split <;> simp

end ClassicalFPP.SectionSix
