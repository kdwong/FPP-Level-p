import ClassicalFPP.CoordinateHyperplane
import ClassicalFPP.SpinResidual

noncomputable section

open CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups

namespace ClassicalFPP.SpinClifford

variable {I : Type} [Fintype I] [LinearOrder I]

/-- The original residual quadratic space in its induced coordinate order. -/
def residualCoordinateIsometry (i₀ : I) :
    (residualForm i₀).IsometryEquiv (realForm ↥(({i₀} : Finset I)ᶜ)) :=
  coordinateHyperplaneIsometry (fun _ : I ↦ (-1 : ℝ)) i₀

theorem residualCoordinateIsometry_symm_basis (i₀ : I) (j : ↥(({i₀} : Finset I)ᶜ)) :
    ((residualCoordinateIsometry i₀).symm (Pi.basisFun ℝ ↥(({i₀} : Finset I)ᶜ) j)).val =
      Pi.basisFun ℝ I j.val :=
  coordinateHyperplaneEquiv_symm_basis i₀ j

/-- This is an equivalence with the actual residual Spin group. -/
def residualCoordinateSpinEquiv (i₀ : I) :
    compactSpin ↥(({i₀} : Finset I)ᶜ) ≃* spinGroup (residualForm i₀) where
  toFun := spinMap (residualCoordinateIsometry i₀).symm.toIsometry
  invFun := spinMap (residualCoordinateIsometry i₀).toIsometry
  left_inv g := Subtype.ext ((CliffordAlgebra.equivOfIsometry
    (residualCoordinateIsometry i₀)).apply_symm_apply g.val)
  right_inv g := Subtype.ext ((CliffordAlgebra.equivOfIsometry
    (residualCoordinateIsometry i₀)).symm_apply_apply g.val)
  map_mul' := (spinMap (residualCoordinateIsometry i₀).symm.toIsometry).map_mul

def residualCoordinateSpinHomeomorph (i₀ : I)
    [TopologicalSpace (CliffordAlgebra (residualForm i₀))]
    [IsModuleTopology ℝ (CliffordAlgebra (residualForm i₀))]
    [TopologicalSpace (CliffordAlgebra (realForm ↥(({i₀} : Finset I)ᶜ)))]
    [IsModuleTopology ℝ (CliffordAlgebra (realForm ↥(({i₀} : Finset I)ᶜ)))] :
    compactSpin ↥(({i₀} : Finset I)ᶜ) ≃ₜ* spinGroup (residualForm i₀) where
  toMulEquiv := residualCoordinateSpinEquiv i₀
  continuous_toFun := continuous_spinMap (residualCoordinateIsometry i₀).symm.toIsometry
  continuous_invFun := continuous_spinMap (residualCoordinateIsometry i₀).toIsometry

/-- The complex coordinate embedding inserts zero on the fixed axis. -/
def residualComplexCoordinateEmbedding (i₀ : I) :
    form ↥(({i₀} : Finset I)ᶜ) →qᵢ form I where
  toLinearMap := (LinearMap.ker (LinearMap.proj i₀ : (I → ℂ) →ₗ[ℂ] ℂ)).subtype.comp
    (coordinateHyperplaneEquiv (R := ℂ) i₀).symm.toLinearMap
  map_app' v := (coordinateHyperplaneIsometry (fun _ : I ↦ ((-1 : ℝ) : ℂ)) i₀).symm.map_app v

theorem residualComplexCoordinateEmbedding_basis (i₀ : I) (j : ↥(({i₀} : Finset I)ᶜ)) :
    residualComplexCoordinateEmbedding i₀ (Pi.basisFun ℂ ↥(({i₀} : Finset I)ᶜ) j) =
      Pi.basisFun ℂ I j.val :=
  coordinateHyperplaneEquiv_symm_basis i₀ j

theorem residualComplexCliffordMap_basis (i₀ : I) (j : ↥(({i₀} : Finset I)ᶜ)) :
    CliffordAlgebra.map (residualComplexCoordinateEmbedding i₀)
      (CliffordAlgebra.ι (form ↥(({i₀} : Finset I)ᶜ)) (Pi.basisFun ℂ ↥(({i₀} : Finset I)ᶜ) j)) =
        CliffordAlgebra.ι (form I) (Pi.basisFun ℂ I j.val) := by
  rw [CliffordAlgebra.map_apply_ι, residualComplexCoordinateEmbedding_basis]

variable {X : Type*} [AddCommGroup X] [Module ℂ X]
  (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X)

/-- The residual coordinate action acts on the original representation space. -/
def residualCoordinateAction (i₀ : I) :
    CliffordAlgebra (form ↥(({i₀} : Finset I)ᶜ)) →ₐ[ℂ] Module.End ℂ X :=
  F.comp (CliffordAlgebra.map (residualComplexCoordinateEmbedding i₀))

theorem coordinate_residualCoordinateAction (i₀ : I) (j : ↥(({i₀} : Finset I)ᶜ)) :
    coordinate (residualCoordinateAction F i₀) j = coordinate F j.val := by
  change F (CliffordAlgebra.map (residualComplexCoordinateEmbedding i₀)
    (CliffordAlgebra.ι (form ↥(({i₀} : Finset I)ᶜ)) (Pi.basisFun ℂ ↥(({i₀} : Finset I)ᶜ) j))) =
      F (CliffordAlgebra.ι (form I) (Pi.basisFun ℂ I j.val))
  rw [residualComplexCliffordMap_basis]

end ClassicalFPP.SpinClifford
