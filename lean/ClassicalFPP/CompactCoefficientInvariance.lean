import ClassicalFPP.CompactBottomLayerHermitianCoefficient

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
local notation "δ" => Q.compactLeviCoordinateConjugation hP

private abbrev nilradicalCoaction : TauCeti.Comodule ℂ B (N) := Q.compactOppositeRadicalCoaction hC hB
local notation "cN" => Q.nilradicalCoaction hC hB

attribute [local instance] bottomCoefficientNilradicalFinite
  bottomCoefficientDeterminantFinite bottomHermitianSourceAddCommGroup
  bottomHermitianTargetAddCommGroup

variable (Z : Representations.{u} Q.leviPair)
  (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
  (b : Z.InvariantHermitianForm (Q.leviPairConjugation hP))

private abbrev normalizedCoefficientCoaction : TauCeti.Comodule ℂ B Z.V :=
  (Q.compactOppositeLeviCoefficient hC hB Z).coaction

open private normalized_coefficient_atPoint
  from ClassicalFPP.CompactBottomLayerDeterminantCancellation

set_option maxHeartbeats 320000 in
private theorem invariant_compactCoefficient (p : WithConv (B →ₐ[ℂ] ℂ)) (v w : Z.V) :
      b.toForm (atPoint ((δ).point p).ofConv (Q.normalizedCoefficientCoaction hC hB Z) v)
        (atPoint p.ofConv (Q.normalizedCoefficientCoaction hC hB Z) w) = b.toForm v w := by
    have hv (r : B →ₐ[ℂ] ℂ) (z : Z.V) :
        atPoint r (Q.normalizedCoefficientCoaction hC hB Z) z =
          atPoint r (Q.normalizedLevi Z).coaction z :=
      (normalized_coefficient_atPoint Q hC hB Z r z).trans
        (Q.normalizedLevi_atPoint_action Z r z).symm
    exact (congrArg₂ (fun v' w' : Z.V ↦ b.toForm v' w')
      (hv ((δ).point p).ofConv v) (hv p.ofConv w)).trans
      ((Q.normalizedLeviInvariantHermitianForm Z hP b).compactInvariant p v w)

set_option maxHeartbeats 480000 in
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
  exact lineTensorHermitianForm_atPoint (U := ⋀[ℂ]^Q.degree (N)) (W := Z.V) (δ) (exteriorPowerComodule (cN) Q.degree)
    (Q.normalizedCoefficientCoaction hC hB Z) φ b.toForm (fun p ↦ (atPoint p (cN)).det)
    ha (Q.compactOpposite_det_conjugate_mul hC hB hP)
    (Q.invariant_compactCoefficient hC hB hP Z b) p x y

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
