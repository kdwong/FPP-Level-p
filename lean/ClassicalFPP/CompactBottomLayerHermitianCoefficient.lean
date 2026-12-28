import ClassicalFPP.CompactOppositeDeterminantHermitian
import ClassicalFPP.CompactBottomLayerDeterminantCancellation

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (hP : P.AdjointDefinedOverReal)

local notation "N" => Q.compactOppositeNilradical
local notation "V" => Q.noncompactRadicalSubspace

local instance bottomCoefficientNilradicalFinite : FiniteDimensional ℂ (N) :=
  Module.Finite.of_injective Q.compactOppositeNilradicalSpaceEquiv.toLinearMap
    Q.compactOppositeNilradicalSpaceEquiv.injective

local instance bottomCoefficientDeterminantFinite : FiniteDimensional ℂ (⋀[ℂ]^Q.degree (N)) :=
  Module.Finite.of_basis ((Module.finBasis ℂ (N)).exteriorPower Q.degree)

include hC hB in
/-- The actual compact opposite determinant line admits a scalar identification. -/
theorem compactOppositeDeterminantScalarEquiv_nonempty :
    Nonempty ((⋀[ℂ]^Q.degree (N)) ≃ₗ[ℂ] ℂ) := by
  apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
  rw [exteriorPower.finrank_eq, Q.finrank_compactOppositeNilradical hC hB,
    Nat.choose_self, Module.finrank_self]

variable (Z : Representations.{u} Q.leviPair)
  (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
  (b : Z.InvariantHermitianForm (Q.leviPairConjugation hP))

local instance bottomHermitianSourceAddCommGroup :
    AddCommGroup (Q.CompactOppositeDeterminantLeviSpace hC hB Z) := TensorProduct.addCommGroup

local instance bottomHermitianTargetAddCommGroup :
    AddCommGroup (DeterminantLine (V) ⊗[ℂ] Z.V) := TensorProduct.addCommGroup

/-- The original inducing form tensored with a positive compact determinant line,
on precisely the normalized bottom-layer coefficient. -/
def compactBottomLayerCoefficientSourceForm :
    Q.CompactOppositeDeterminantLeviSpace hC hB Z →ₗ⋆[ℂ]
      Q.CompactOppositeDeterminantLeviSpace hC hB Z →ₗ[ℂ] ℂ :=
  lineTensorHermitianForm (W := Z.V) φ b.toForm

/-- The compatible positive-line normalization of the noncompact determinant coefficient. -/
def compactBottomLayerCoefficientTargetForm :
    (DeterminantLine (V) ⊗[ℂ] Z.V) →ₗ⋆[ℂ] (DeterminantLine (V) ⊗[ℂ] Z.V) →ₗ[ℂ] ℂ :=
  lineTensorHermitianForm ((Q.compactBottomLayerDeterminantLineEquiv hC hB).symm.trans φ) b.toForm

theorem compactBottomLayerCoefficientSourceForm_symm :
    (Q.compactBottomLayerCoefficientSourceForm hC hB hP Z φ b).IsSymm :=
  lineTensorHermitianForm_symm φ b.toForm b.hermitian

theorem compactBottomLayerCoefficientTargetForm_symm :
    (Q.compactBottomLayerCoefficientTargetForm hC hB hP Z φ b).IsSymm :=
  lineTensorHermitianForm_symm _ b.toForm b.hermitian

/-- The actual normalized coefficient comparison preserves the full Hermitian
pairing, with compatible positive determinant normalizations. -/
theorem compactBottomLayerNormalizedCoefficient_isometry
    (x y : Q.CompactOppositeDeterminantLeviSpace hC hB Z) :
    Q.compactBottomLayerCoefficientTargetForm hC hB hP Z φ b
        (Q.compactBottomLayerNormalizedCoefficientEquiv hC hB Z x)
        (Q.compactBottomLayerNormalizedCoefficientEquiv hC hB Z y) =
      Q.compactBottomLayerCoefficientSourceForm hC hB hP Z φ b x y :=
  lineTensorHermitianForm_cancel (Q.compactBottomLayerDeterminantLineEquiv hC hB) φ b.toForm x y

/-- Positivity of the normalized source coefficient is exactly positivity of the inducing form. -/
theorem compactBottomLayerCoefficientSourceForm_positive_iff :
    (∀ x, x ≠ 0 → 0 < (Q.compactBottomLayerCoefficientSourceForm hC hB hP Z φ b x x).re) ↔
      ∀ z, z ≠ 0 → 0 < (b.toForm z z).re :=
  lineTensorHermitianForm_positive_iff φ b.toForm

/-- Positivity of the noncompact determinant coefficient is exactly positivity of the inducing form. -/
theorem compactBottomLayerCoefficientTargetForm_positive_iff :
    (∀ x, x ≠ 0 → 0 < (Q.compactBottomLayerCoefficientTargetForm hC hB hP Z φ b x x).re) ↔
      ∀ z, z ≠ 0 → 0 < (b.toForm z z).re :=
  lineTensorHermitianForm_positive_iff _ b.toForm

end ClassicalFPP.ProperThetaStableParabolic
