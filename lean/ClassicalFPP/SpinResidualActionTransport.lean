import ClassicalFPP.SpinResidualCoordinates

noncomputable section

open CliffordAlgebra Langlands.RealCoveringGroups

namespace ClassicalFPP.SpinClifford

variable {I : Type} [Fintype I] [LinearOrder I]

private theorem complexify_basis (j : I) :
    complexifyCoordinateClifford (fun _ : I ↦ (-1 : ℝ))
      (CliffordAlgebra.ι (realForm I) (Pi.basisFun ℝ I j)) =
      CliffordAlgebra.ι (form I) (Pi.basisFun ℂ I j) := by
  rw [complexifyCoordinateClifford_ι]
  congr 1
  funext k
  change ((Pi.basisFun ℝ I j k : ℝ) : ℂ) = Pi.basisFun ℂ I j k
  by_cases h : k = j <;> simp [Pi.basisFun_apply, h]

/-- Complexification commutes with the original complementary-coordinate embedding. -/
theorem residualComplexification (i₀ : I)
    (x : CliffordAlgebra (realForm ↥(({i₀} : Finset I)ᶜ))) :
    CliffordAlgebra.map (residualComplexCoordinateEmbedding i₀)
      (complexifyCoordinateClifford (fun _ : ↥(({i₀} : Finset I)ᶜ) ↦ (-1 : ℝ)) x) =
    complexifyCoordinateClifford (fun _ : I ↦ (-1 : ℝ))
      (CliffordAlgebra.map (residualEmbedding i₀)
        (CliffordAlgebra.map (residualCoordinateIsometry i₀).symm.toIsometry x)) := by
  let M := CliffordAlgebra.map (residualComplexCoordinateEmbedding i₀)
  let N := (CliffordAlgebra.map (residualEmbedding i₀)).comp
    (CliffordAlgebra.map (residualCoordinateIsometry i₀).symm.toIsometry)
  have h : (M.restrictScalars ℝ).comp
      (complexifyCoordinateClifford (fun _ : ↥(({i₀} : Finset I)ᶜ) ↦ (-1 : ℝ))) =
      (complexifyCoordinateClifford (fun _ : I ↦ (-1 : ℝ))).comp N := by
    apply CliffordAlgebra.hom_ext
    apply (Pi.basisFun ℝ ↥(({i₀} : Finset I)ᶜ)).ext
    intro j
    change M (complexifyCoordinateClifford (fun _ : ↥(({i₀} : Finset I)ᶜ) ↦ (-1 : ℝ))
      (CliffordAlgebra.ι _ (Pi.basisFun ℝ _ j))) =
      complexifyCoordinateClifford (fun _ : I ↦ (-1 : ℝ)) (N (CliffordAlgebra.ι _ _))
    dsimp only [M, N, AlgHom.comp_apply]
    rw [complexify_basis, residualComplexCliffordMap_basis,
      CliffordAlgebra.map_apply_ι, CliffordAlgebra.map_apply_ι]
    change _ = complexifyCoordinateClifford (fun _ : I ↦ (-1 : ℝ))
      (CliffordAlgebra.ι (realForm I)
        ((residualCoordinateIsometry i₀).symm (Pi.basisFun ℝ _ j)).val)
    rw [residualCoordinateIsometry_symm_basis, complexify_basis]
  exact DFunLike.congr_fun h x

/-- The coordinate Clifford action restricts to the original residual Spin action. -/
theorem fullRepresentation_residualCoordinateAction
    {X : Type*} [AddCommGroup X] [Module ℂ X]
    (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X) (i₀ : I)
    (g : compactSpin ↥(({i₀} : Finset I)ᶜ)) :
    fullRepresentation (residualCoordinateAction F i₀) g =
      fullRepresentation F (residualInclusion i₀ (residualCoordinateSpinEquiv i₀ g)) :=
  congrArg F (residualComplexification i₀ g.val)

end ClassicalFPP.SpinClifford
