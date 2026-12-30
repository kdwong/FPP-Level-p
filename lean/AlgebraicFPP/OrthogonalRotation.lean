import AlgebraicFPP.CompactCentralPoint
import ClassicalFPP.SectionSevenNoncompactWeights

/-! The adjoint action of simultaneous half-turns on an even row.
The two row signs depend only on the difference of the weights
of the corresponding diagonal entries. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2500
set_option maxHeartbeats 640000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing

variable (E I F K : Type) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)) (D : CompactWeightData P)
  (hθ : P.theta = signatureRealCartan E I F K)
  (hD : D.h = signatureStandardCompactCartan E I F K P)

local notation "J" => OrthogonalCompactIndex E I F K
local notation "opp" => orthogonalCompactOpposite E I F K
local notation "opinv" => orthogonalCompactOpposite_involutive E I F K
local notation "color" => orthogonalRowColor E I F K
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K
local notation "Φ" => signaturePairedComplexificationEquiv E I F K
local notation "ψ" => signatureCompactLieHom E I F K P
local notation "coords" => signatureChosenCompactCartanEquiv E I F K P D hθ hD
local notation "e₀" => signatureChosenCompactDualBasis E I F K P D hθ hD
local notation "wt" => signatureChosenCompactWeight E I F K P D hθ hD


variable [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]

private theorem phase_difference {z : ℂ} (hz : z ≠ 0) (d u v : ℤ)
    (hu : (-1 : ℂ) ^ u = z ^ (d * u)) (hv : (-1 : ℂ) ^ v = z ^ (d * v)) :
    z ^ (d * (u - v)) = (-1 : ℂ) ^ u * (-1 : ℂ) ^ v := by
  rw [mul_sub,zpow_sub₀ hz,← hu,← hv,div_eq_mul_inv,← _root_.inv_zpow,inv_neg,inv_one]

/-- If the sign attached to the diagonal integer weight is the
row sign up to a common scalar, the induced adjoint action is θ. -/
theorem signature_rotation_eigen (H : D.h) (w : J → ℤ)
    (diag : ∀ i : J, signatureCartanDiagonalCoordinate (coords H) i = (w i : ℂ))
    (s : ℂ) (hs : s * s = 1)
    (parity : ∀ i, (-1 : ℂ) ^ w i = s * rowSign (color i))
    (d : ℤ) (z : ℂ) (hz : z ≠ 0) (hd : z ^ d = -1)
    (n : ℤ) (x : 𝔤) (hx : (d : ℂ) • ⁅((H : P.k) : 𝔤),x⁆ = (n : ℂ) • x) :
    z ^ n • x = complexificationLieEquiv P.theta x := by
  apply (Φ).injective
  rw [map_smul]
  apply Subtype.ext
  have ht : (Φ (complexificationLieEquiv P.theta x)).val =
      matrixTheta (color) (Φ x).val := by
    rw [hθ]
    exact signaturePairedComplexificationEquiv_theta E I F K x
  change z ^ n • (Φ x).val = (Φ (complexificationLieEquiv P.theta x)).val
  rw [ht]
  apply Matrix.ext
  intro i j
  change z ^ n * (Φ x).val i j = (rowSign (color i) * rowSign (color j)) * (Φ x).val i j
  by_cases hij : (Φ x).val i j = 0
  · rw [hij,mul_zero,mul_zero]
  have hm := congrArg (Φ) hx
  rw [map_smul,LieEquiv.map_lie,map_smul] at hm
  have he := congrArg (fun M : skewAdjointMatricesLieSubalgebra
    (orthogonalPairingMatrix (opp)) ↦ M.val i j) hm
  change (d : ℂ) * ⁅(ψ H.val).val, (Φ x).val⁆ i j = (n : ℂ) * (Φ x).val i j at he
  rw [signature_paired_diagonal E I F K P D hθ hD H,Ring.lie_def,Matrix.sub_apply,
    Matrix.diagonal_mul,Matrix.mul_diagonal,diag,diag,mul_comm ((Φ x).val i j),
    ← sub_mul,← mul_assoc] at he
  have hn : d * (w i - w j) = n := by
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_mul,Int.cast_sub]
    exact mul_right_cancel₀ hij he
  have hp (u : ℤ) : (-1 : ℂ) ^ u = z ^ (d * u) := by rw [_root_.zpow_mul,hd]
  rw [← hn,phase_difference hz _ _ _ (hp _) (hp _),parity,parity,
    mul_mul_mul_comm s _ s _,hs,one_mul]

end ClassicalFPP.SectionSeven
