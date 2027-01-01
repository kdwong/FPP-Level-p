import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagCartanMatrices
import AlgebraicFPP.SignatureSmallType

/-! The tangent matrix of a compact Cartan point in the two original summands. -/
set_option Elab.async false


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
open CompactFactor SectionSeven Langlands.LinearAlgebraicGroups
open scoped Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)


local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "opp" => orthogonalCompactOpposite (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "Ix" => Fin a ⊕ Fin b
local notation "dC" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "color" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)
open SectionSeven.Axes
variable {n c : ℕ}
local notation "Row₁" => CompactRowIndex (Fin ε) (Fin a)
local notation "Row₂" => CompactRowIndex (Fin δ) (Fin b)
local notation "U₀" => orthogonalCompactBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "V₀" => orthogonalCompactBasisInverse (Fin ε) (Fin a) (Fin δ) (Fin b)

theorem signature_real_cartan_blocks (t : D.h) :
    signatureRealCompactMatrix P (P.compactTangentEquiv t.val) =
    Matrix.fromBlocks (realRowMatrix (Fin ε) (fun i ↦ (basis₀) (.inl i) t)) 0 0
      (realRowMatrix (Fin δ) (fun i ↦ (basis₀) (.inr i) t)) := by
  have he := signature_row_change P (P.compactTangentEquiv t.val)
  rw [P.compactTangentEquiv_inclusion, signature_compact_diagonal P hθ D hD,
    ← real_rows_matrix] at he
  have hc := congrArg (fun X : Matrix (Idx) (Idx) ℂ ↦ X * V₀) he
  simp only [Matrix.mul_assoc,orthogonalCompactBasis_mul_inverse, Matrix.mul_one] at hc
  exact hc

#print axioms signature_real_cartan_blocks
end ClassicalFPP.SectionSix
