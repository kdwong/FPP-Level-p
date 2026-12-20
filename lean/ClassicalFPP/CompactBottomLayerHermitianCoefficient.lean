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
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (hP : P.AdjointDefinedOverReal)

local notation "N" => Q.compactOppositeNilradical
local notation "V" => Q.noncompactRadicalSubspace
local notation "δ" => Q.compactLeviCoordinateConjugation hP

private abbrev nilradicalCoaction : TauCeti.Comodule ℂ B (N) := Q.compactOppositeRadicalCoaction hC hB
local notation "cN" => Q.nilradicalCoaction hC hB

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

variable (Z : PairModule.{u} Q.leviPair)
  (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
  (b : Z.InvariantHermitianForm (Q.leviPairConjugation hP))

private abbrev normalizedCoefficientCoaction : TauCeti.Comodule ℂ B Z.V :=
  (Q.compactOppositeLeviCoefficient hC hB Z).coaction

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

set_option backward.isDefEq.respectTransparency false in
/-- The normalized source coefficient pairing is invariant under all conjugate
compact Levi point pairs. No positivity of the inducing form is assumed. -/
theorem compactBottomLayerCoefficientSourceForm_atPoint
    (p : WithConv (B →ₐ[ℂ] ℂ)) (x y : Q.CompactOppositeDeterminantLeviSpace hC hB Z) :
    Q.compactBottomLayerCoefficientSourceForm hC hB hP Z φ b
      (atPoint ((δ).point p).ofConv (Q.compactOppositeDeterminantLeviCoaction hC hB Z) x)
      (atPoint p.ofConv (Q.compactOppositeDeterminantLeviCoaction hC hB Z) y) =
        Q.compactBottomLayerCoefficientSourceForm hC hB hP Z φ b x y := by
  have ha (p : B →ₐ[ℂ] ℂ) (ξ : ⋀[ℂ]^Q.degree (N)) :
      atPoint p (exteriorPowerComodule (cN) Q.degree) ξ = (atPoint p (cN)).det • ξ :=
    topExterior_atPoint_of_finrank_eq (W := N) (cN) Q.degree
      (Q.finrank_compactOppositeNilradical hC hB) p ξ
  have hb (p : WithConv (B →ₐ[ℂ] ℂ)) (v w : Z.V) :
      b.toForm (atPoint ((δ).point p).ofConv (Q.normalizedCoefficientCoaction hC hB Z) v)
        (atPoint p.ofConv (Q.normalizedCoefficientCoaction hC hB Z) w) = b.toForm v w :=
    (Q.normalizedLeviInvariantHermitianForm Z hP b).compactInvariant p v w
  exact lineTensorHermitianForm_atPoint (δ) (exteriorPowerComodule (cN) Q.degree)
    (Q.normalizedCoefficientCoaction hC hB Z) φ b.toForm (fun p ↦ (atPoint p (cN)).det)
    ha (Q.compactOpposite_det_conjugate_mul hC hB hP) hb p x y

set_option backward.isDefEq.respectTransparency false in
/-- The isometric noncompact determinant coefficient pairing is rationally invariant. -/
theorem compactBottomLayerCoefficientTargetForm_atPoint
    (p : WithConv (B →ₐ[ℂ] ℂ)) (x y : DeterminantLine (V) ⊗[ℂ] Z.V) :
    Q.compactBottomLayerCoefficientTargetForm hC hB hP Z φ b
      (atPoint ((δ).point p).ofConv (Q.noncompactDeterminantCoefficientCoaction hC hB Z) x)
      (atPoint p.ofConv (Q.noncompactDeterminantCoefficientCoaction hC hB Z) y) =
        Q.compactBottomLayerCoefficientTargetForm hC hB hP Z φ b x y :=
  hermitianForm_atPoint_of_isometryEquiv (δ)
    (Q.compactOppositeDeterminantLeviCoaction hC hB Z) (Q.noncompactDeterminantCoefficientCoaction hC hB Z)
    (Q.compactBottomLayerNormalizedCoefficientEquiv hC hB Z)
    (Q.compactBottomLayerCoefficientSourceForm hC hB hP Z φ b)
    (Q.compactBottomLayerCoefficientTargetForm hC hB hP Z φ b)
    (Q.compactBottomLayerNormalizedCoefficientEquiv_colinear hC hB Z)
    (Q.compactBottomLayerNormalizedCoefficient_isometry hC hB hP Z φ b)
    (Q.compactBottomLayerCoefficientSourceForm_atPoint hC hB hP Z φ b) p x y

end ClassicalFPP.ProperThetaStableParabolic
