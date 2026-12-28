import ClassicalFPP.CompactBottomLayerMultiplicityAdjoint
import ClassicalFPP.HermitianCohomologySign

noncomputable section

set_option maxHeartbeats 10000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  (hB : AlgebraicPointsSeparate B)
  (Z : Representations.{u} Q.leviPair)
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  (hreal : P.AdjointDefinedOverReal)
  (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
  (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))

local notation "OT" => Q.compactOppositeTypeCoefficient hC hB T
local notation "QT" => Q.CompactOppositeNilradicalCoinvariants hC hB (OT)
local notation "U" => Q.CompactOppositeDeterminantLeviSpace hC hB Z
local instance compactSignedTypeFinite : FiniteDimensional ℂ (OT).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance compactSignedQuotientAddGroup : AddCommGroup (QT) := Submodule.Quotient.addCommGroup _
local instance compactSignedSourceAddGroup : AddCommGroup (U) := TensorProduct.addCommGroup
local instance compactSignedQuotientCoaction : TauCeti.Comodule ℂ B (QT) :=
  Q.compactOppositeNilradicalCoinvariantCoaction hC hB OT
local instance compactSignedSourceCoaction : TauCeti.Comodule ℂ B (U) :=
  Q.compactOppositeDeterminantLeviCoaction hC hB Z

/-- The fixed cohomological sign cancels on a positive diagonal of the
actual Levi multiplicity form. -/
theorem compactBottomLayerMultiplicity_signed_positive
    (bT : T.InvariantHermitianForm (P.compactLiePairConjugation hC hreal))
    (hposT : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re)
    (hs : Nontrivial (QT) ∧
      ∀ S : TauCeti.Subcomodule ℂ B (QT), S = ⊥ ∨ S = ⊤)
    (hposZ : ∀ z : Z.V, z ≠ 0 → 0 < (bZ.toForm z z).re)
    (m : Hom ℂ B (QT) (U)) (hm : m ≠ 0) (t : T.V) (ht : t ≠ 0) :
    0 < (ClassicalFPP.hermitianCohomologySign Q.degree •
      (ClassicalFPP.hermitianCohomologySign Q.degree •
        ((conj (Q.compactBottomLayerLeviMultiplicityForm hC hB Z T hreal φ
          bZ bT hposT m m) / (Module.finrank ℂ T.V : ℂ)) *
          bT.toForm t t))).re := by
  have hpB := Q.compactBottomLayerLeviMultiplicityForm_positive hC hB Z T hreal φ bZ
    bT hposT hs hposZ m hm
  have hpT := hposT t ht
  letI : Nontrivial T.V := nontrivial_of_ne t 0 ht
  have hiT : (bT.toForm t t).im = 0 :=
    Complex.conj_eq_iff_im.mp (bT.hermitian.eq t t)
  exact ClassicalFPP.hermitianCohomologySign_positive_factor
    Q.degree (Module.finrank ℂ T.V) (Module.finrank_pos (R := ℂ) (M := T.V))
    _ _ hpB hpT hiT

end ClassicalFPP.ProperThetaStableParabolic
