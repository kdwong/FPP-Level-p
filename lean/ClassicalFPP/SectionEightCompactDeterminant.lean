import ClassicalFPP.SectionEightDefiningProjection
import ClassicalFPP.DeterminantIsotypicUntwist

/-! The differential of the determinant of the defining compact action. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
open RationalComodule WithConv
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "opp" => opposite (n := n)
local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (opp))
local notation "B₀" => ℂ ⊗[ℝ] A
local notation "V" => Fin n → ℂ
local notation "e" => Pi.basisFun ℂ (Fin n)
open TauCeti.Comodule
namespace StarCoordinates
variable (C : StarCoordinates D n) (p : DefiningProjection P C.phi)

/-- The determinant of the action on the first isotropic half. -/
def compactDeterminant (C : StarCoordinates D n) (p : DefiningProjection P C.phi) : GroupLike ℂ (B₀) := by
  letI := p.action
  exact ⟨_,isGroupLikeElem_det_coefficientMatrix (C := B₀) (e)⟩

theorem compactDeterminant_diagonal (H : D.h) :
    tangentFunctional (B₀) (P.compactTangentEquiv H.val) (C.compactDeterminant p : B₀) =
      ∑ i, C.coords H i := by
  letI := p.action
  let Z := P.compactTangentEquiv H.val
  change tangentFunctional (B₀) Z
    (Matrix.det (TauCeti.Comodule.coefficientMatrix (C := B₀) (e))) = _
  rw [tangent_det_coefficientMatrix,LinearMap.trace_eq_matrix_trace ℂ (e),Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  change LinearMap.toMatrix (e) (e) (lieAction (B := B₀) (V) Z) i i = _
  rw [LinearMap.toMatrix_apply,Pi.basisFun_repr]
  unfold Z
  rw [p.differential,P.compactTangentEquiv_inclusion,C.diag]
  simp [diagonalEntries]

end StarCoordinates

end ClassicalFPP.SectionEight
