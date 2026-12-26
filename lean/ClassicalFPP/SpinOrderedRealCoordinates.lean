import ClassicalFPP.SpinOrderedCoordinates

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped BigOperators

namespace ClassicalFPP.SpinClifford

variable {I J : Type} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]

def coordinateRealIsometryEquiv (e : I ≃ J) : (realForm I).IsometryEquiv (realForm J) where
  toLinearEquiv := LinearEquiv.funCongrLeft ℝ ℝ e.symm
  map_app' x := by
    dsimp only [LinearEquiv.funCongrLeft, LinearEquiv.ofLinearMap, LinearMap.funLeft]
    simp only [realForm, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, Function.comp_apply]
    exact Equiv.sum_comp e.symm (fun i : I ↦ (-1 : ℝ) * (x i * x i))

/-- The corresponding isomorphism of actual real Spin groups. -/
def coordinateRealSpinEquiv (e : I ≃ J) : compactSpin I ≃* compactSpin J where
  toFun := spinMap (coordinateRealIsometryEquiv e).toIsometry
  invFun := spinMap (coordinateRealIsometryEquiv e).symm.toIsometry
  left_inv g := Subtype.ext ((CliffordAlgebra.equivOfIsometry
    (coordinateRealIsometryEquiv e)).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((CliffordAlgebra.equivOfIsometry
    (coordinateRealIsometryEquiv e)).apply_symm_apply g.val)
  map_mul' := (spinMap (coordinateRealIsometryEquiv e).toIsometry).map_mul

/-- Real and complex coordinate relabellings are compatible with Clifford complexification. -/
theorem coordinateComplexification (e : I ≃ J) (x : CliffordAlgebra (realForm I)) :
    CliffordAlgebra.map (coordinateIsometryEquiv e).toIsometry
      (complexifyCoordinateClifford (fun _ : I ↦ (-1 : ℝ)) x) =
    complexifyCoordinateClifford (fun _ : J ↦ (-1 : ℝ))
      (CliffordAlgebra.map (coordinateRealIsometryEquiv e).toIsometry x) := by
  let M := CliffordAlgebra.map (coordinateIsometryEquiv e).toIsometry
  let N := CliffordAlgebra.map (coordinateRealIsometryEquiv e).toIsometry
  have h : (M.restrictScalars ℝ).comp
      (complexifyCoordinateClifford (fun _ : I ↦ (-1 : ℝ))) =
      (complexifyCoordinateClifford (fun _ : J ↦ (-1 : ℝ))).comp N := by
    apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    change M (complexifyCoordinateClifford (fun _ : I ↦ (-1 : ℝ))
      (CliffordAlgebra.ι _ v)) =
      complexifyCoordinateClifford (fun _ : J ↦ (-1 : ℝ)) (N (CliffordAlgebra.ι _ v))
    dsimp only [M, N]
    rw [complexifyCoordinateClifford_ι, CliffordAlgebra.map_apply_ι,
      CliffordAlgebra.map_apply_ι, complexifyCoordinateClifford_ι]
    rfl
  exact DFunLike.congr_fun h x

end ClassicalFPP.SpinClifford
