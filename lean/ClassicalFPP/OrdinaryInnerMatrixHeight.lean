import ClassicalFPP.OrdinaryInnerRadical
import ClassicalFPP.SectionFourMatrixHeightOrder
import ClassicalFPP.SectionFourMatrixRootOperators

/-! Regularity of the folded heights on an inner matrix factor. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

open SectionFour
attribute [local instance] LieRing.ofAssociativeRing

universe u

variable {A B O T g₀ : Type u}
  [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [CommRing O] [HopfAlgebra ℂ O] [CommRing T] [HopfAlgebra ℂ T]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} {C : BottomLayerCartan D Q}
  {alpha : Module.Dual ℂ D.h} {G : CartanGeometry Q D C alpha}
  (J : InductionGeometry G O T)

local notation "j" => LieSubalgebra.inclusion G.cartan_le_levi

/-- The heights of the ordinary grading on a diagonal matrix factor are
distinct. A repeated height would give an off-diagonal matrix unit in
the centralizer of the grading, which is the common Cartan. -/
theorem innerMatrixFactor_height_injective
    (m : ℕ) {S : Type u} [LieRing S] [LieAlgebra ℂ S]
    (e : (Matrix (Fin m) (Fin m) ℂ × S) ≃ₗ⁅ℂ⁆ Q.l)
    (r : G.cartan →ₗ⁅ℂ⁆ matrixDiagonalLie m)
    (hr : ∀ H : G.cartan, (e.symm ((j) H)).1 = (r H).val)
    (v : Fin m → ℝ)
    (hY : (r J.ordinaryGrading).val = Matrix.diagonal (fun a ↦ (v a : ℂ))) :
    Function.Injective v := by
  intro a b hab
  by_contra hne
  let x : Matrix (Fin m) (Fin m) ℂ := Matrix.single a b 1
  let X := e (x, (0 : S))
  have hx : ⁅(r J.ordinaryGrading).val, x⁆ = 0 := by
    rw [show x = Matrix.single a b 1 from rfl, matrixDiagonal_lie_single,
      matrixDiagonalDifference_apply, hY]
    simp only [Matrix.diagonal_apply_eq, hab, sub_self, zero_smul]
  have hX : X ∈ J.innerCartan := by
    rw [J.innerCartan_eq_centralizer]
    change ⁅(j) J.ordinaryGrading, X⁆ = 0
    apply e.symm.injective
    change e.symm ⁅(j) J.ordinaryGrading, X⁆ = e.symm 0
    calc
      _ = ⁅e.symm ((j) J.ordinaryGrading), e.symm X⁆ := e.symm.map_lie _ _
      _ = 0 := by
        rw [show e.symm X = (x, (0 : S)) from e.symm_apply_apply _]
        change (⁅(e.symm ((j) J.ordinaryGrading)).1, x⁆,
          ⁅(e.symm ((j) J.ordinaryGrading)).2, (0 : S)⁆) = (0, 0)
        rw [hr, hx, lie_zero]
      _ = _ := (map_zero e.symm).symm
  let H := (J.innerCartanEquiv).symm ⟨X, hX⟩
  have he : (j) H = X := Subtype.ext rfl
  have h := hr H
  rw [he, show e.symm X = (x, (0 : S)) from e.symm_apply_apply _] at h
  have hzero : (r H).val a b = 0 := (r H).property hne
  have hentry := congrFun (congrFun h a) b
  rw [hzero] at hentry
  norm_num [x, Matrix.single_apply] at hentry

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
