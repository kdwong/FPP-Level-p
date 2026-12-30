import AlgebraicFPP.OrthogonalRealMatrix
import ClassicalFPP.SectionSixRealCompactCartan
import ClassicalFPP.SectionSevenSpinTorus

/-! Even integral columns of the spin torus in the defining representation. -/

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
open CompactFactor SectionSeven IsotropicRescaling
open scoped Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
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
local notation "e₀" => Basis.ofEquivFun (coords)
local notation "len" => signatureLength (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "M₀" => orthogonalPairingMatrix (opp)
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "κ₁" => (CoordinateConjugation.complexification A₀).tangent

def signatureColumn (ε δ : ℕ) (j : Fin a ⊕ Fin b) :
    OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b) → ℤ :=
  signatureCartanWeight (fun i ↦ if Sum.inl i = j then 1 else 0)
    (fun k ↦ if Sum.inr k = j then 1 else 0)

theorem signature_axis_matrix (j : Ix) :
    ((φ) ((2 : ℂ) • ((e₀) j).val.val)).val =
      Matrix.diagonal (fun i ↦ (2 : ℂ) * (signatureColumn ε δ j i : ℂ)) := by
  have ht : (coords) ((e₀) j) = Pi.single j (1 : ℂ) := by
    simp only [Basis.coe_ofEquivFun]
    exact (coords).apply_symm_apply _
  have he : ((φ) ((e₀) j).val.val).val = Matrix.diagonal ((dC) ((coords) ((e₀) j))) :=
    signatureChosenCompactCartanEquiv_matrix (Fin ε) (Fin a) (Fin δ) (Fin b)
      P hθ D hD ((e₀) j)
  rw [map_smul]
  change (2 : ℂ) • ((φ) ((e₀) j).val.val).val = _
  rw [he,ht]
  ext i k
  by_cases hik : i = k
  · subst k
    rcases i with (x | i | i) | (y | k | k) <;>
      simp [Matrix.diagonal_apply,signatureCartanDiagonalCoordinate,signatureColumn,
        signatureCartanWeight,compactRowCartanWeight,Pi.single_apply,eq_comm]
  simp [Matrix.diagonal_apply,hik]

theorem signature_axis_rescale (j : Ix) :
    rescale (len) ((φ) ((2 : ℂ) • ((e₀) j).val.val)).val =
      Matrix.diagonal (fun i ↦ (2 : ℂ) * (signatureColumn ε δ j i : ℂ)) := by
  rw [signature_axis_matrix P hθ D hD,rescale_diagonal]

end ClassicalFPP.SectionSix
