import AlgebraicFPP.Symplectic.TensorPieriWeight
import AlgebraicFPP.Symplectic.DiagonalOrbit
import AlgebraicFPP.Symplectic.UnipotentOrbit
import ClassicalFPP.SectionFourOriginalRationalOccurrence
import ClassicalFPP.SectionFourSignExteriorTypes

/-! Rational compact constituents of the two one-box tensor products. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 640000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryPieri
attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

local notation "A[" r "]" => compactSymplecticCoordinateAlgebra r
local notation "G[" r "]" => Matrix.GeneralLinearGroup (Fin r) ℂ
local notation "V[" r "]" => Fin r → ℂ

open Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ}


open TauCeti.Comodule
open private original_compact_projection_ne_zero from ClassicalFPP.SectionFourSignExteriorTypes

/-- Project the highest vector onto a nonzero simple constituent. -/
theorem constituent {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (d : RationalRepresentation A[n+1] W) (μ : Fin (n+1) → ℤ)
    (h : MatrixActionHasHighestWeight (originalCompactMatrixAction (n+1) d) μ) :
    ∃ τ : CompactType A[n+1], RowHighest τ μ := by
  obtain ⟨v,hv,hd,hu⟩ := h
  letI := d
  obtain ⟨τ,f,hf⟩ := original_compact_projection_ne_zero d v hv
  letI := τ.action
  have he := (originalMatrix_intertwines_iff_tangent d τ.action f.toLinearMap).mpr
    (fun D w ↦ (differential_natural D f w).symm)
  refine ⟨τ,f v,hf,orbit_diagonal τ.action μ (f v) ?_,orbit_unipotent τ.action (f v) ?_⟩
  · intro x
    exact (he (diagonal x) v).symm.trans ((congrArg f (hd x)).trans (f.toLinearMap.map_smul _ _))
  intro i j hij
  exact (he (Matrix.single i j 1) v).symm.trans
    ((congrArg f (hu i j hij)).trans (map_zero f))

theorem constituent_of_root_conditions
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (d : RationalRepresentation A[n+1] W) (μ ν : Fin (n+1) → ℤ) (hμ : Antitone μ)
    (τ : CompactType A[n+1]) (hτ : RowHighest τ μ)
    (w : W) (hw : MatrixWeightRootConditions (originalCompactMatrixAction (n+1) d) μ ν w) :
    ∃ δ : CompactType A[n+1], RowHighest δ ν := by
  apply constituent (compactPieriTensorCoaction τ d) ν
  rw [originalCompactPieriTensor_matrixAction]
  have hirr : MatrixActionIrreducible (originalCompactMatrixAction (n+1) τ.action) :=
    matrixActionIrreducible_of_lie _
      (originalCompactType_matrixLieIrreducible_algebraic n
        (compactCoordinateAlgebraicPointsSeparate (n + 1)) τ
        (compactOriginalCoordinate_connected (n + 1)))
  exact tensor_highest _ _ μ ν hμ hirr (originalCompactType_matrixHighestWeight τ μ hτ.native) w hw

end ClassicalFPP.UnitaryPieri
