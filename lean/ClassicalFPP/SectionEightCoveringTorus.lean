import ClassicalFPP.SectionEightDefiningProjection
import AlgebraicFPP.DiagonalMatrixTorus

/-! The doubled diagonal cocharacters of the two compact groups of Section 8. -/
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

namespace StarCoordinates

variable [Nontrivial (Fin n)] (C : StarCoordinates D n) (p : DefiningProjection P C.phi)

/-- The homomorphism with doubled diagonal differential is constructed
from the defining projection, including when the covering group is
nontrivial. -/
def diagonalTorus (p : DefiningProjection P C.phi) : CompactTorusMap D C.axes 2 := by
  letI := p.action
  let D₁ : Fin n → AlgebraicGroupLieAlgebra ℂ (B₀) :=
    fun i ↦ P.compactTangentEquiv (C.axes i)
  have ht := WeightLattice.torus_of_matrix_cover D₁ (e) (C.projection_differential_injective p)
    (C.defining_diagonal p) 2 p.kernel
  refine ⟨ht.choose,fun i ↦ ?_⟩
  simpa only [Nat.cast_ofNat] using ht.choose_spec i

include p in
theorem highest_weight_of_projection (hD : D.HasKillingNorm)
    {μ : CompactType A} {ν : Module.Dual ℂ D.h} (hμ : D.IsHighestWeight μ ν) :
    ∃ m : Fin n → ℤ, Antitone m ∧ (∀ i j, m i % 2 = m j % 2) ∧ ν = C.weight m :=
  C.highest_weight (C.diagonalTorus p) hD hμ

end StarCoordinates

end ClassicalFPP.SectionEight
