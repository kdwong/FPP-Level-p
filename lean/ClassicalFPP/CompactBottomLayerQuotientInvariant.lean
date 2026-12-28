import ClassicalFPP.CompactBottomLayerQuotientPairing
import ClassicalFPP.RationalHermitianQuotient
import ClassicalFPP.HermitianCompactRestriction

set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

/-- The ACTUAL nilradical quotient map intertwines the original rational action. -/
theorem compactOppositeNilradicalCoinvariant_atPoint_mkQ
    (Y : Representations.{u} (Q.compactOppositeParabolicPair hC hB))
    (p : B →ₐ[ℂ] ℂ) (v : Y.V) :
    atPoint p (Q.compactOppositeNilradicalCoinvariantCoaction hC hB Y)
        ((actionCoinvariantRelations (Y.action.toLinearMap.comp
          (LieHom.toLinearMap (LieSubalgebra.incl (Q.compactOppositeNilradical))))).mkQ v) =
      (actionCoinvariantRelations (Y.action.toLinearMap.comp
        (LieHom.toLinearMap (LieSubalgebra.incl (Q.compactOppositeNilradical))))).mkQ
          (atPoint p Y.coaction v) := by
  unfold compactOppositeNilradicalCoinvariantCoaction Representations.subalgebraCoinvariantComodule
  apply actionCoinvariant_atPoint_mkQ

variable (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  (hreal : P.AdjointDefinedOverReal)

local notation "OT" => Q.compactOppositeTypeCoefficient hC hB T
local notation "RT" => actionCoinvariantRelations
  (LinearMap.comp (LieHom.toLinearMap (Representations.action (OT)))
    (LieHom.toLinearMap (LieSubalgebra.incl (Q.compactOppositeNilradical))))
local notation "QT" => Q.CompactOppositeNilradicalCoinvariants hC hB (OT)
local notation "cQT" => Q.compactOppositeNilradicalCoinvariantCoaction hC hB (OT)
local notation "r" => Q.compactLiePairRestriction hC
local notation "γK" => P.compactLiePairConjugation hC hreal
local notation "γ" => Q.compactLieAtLeviGroupConjugation hC hreal

local instance quotientInvariantTypeFinite : FiniteDimensional ℂ (OT).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance quotientInvariantQuotientAddCommGroup : AddCommGroup (QT) :=
  Submodule.Quotient.addCommGroup _

private theorem compactReference_invariant (bT : T.InvariantHermitianForm (γK)) :
    ∀ (p : WithConv (B →ₐ[ℂ] ℂ)) (x y : T.V),
      bT.toForm (atPoint ((γ).coordinate.point p).ofConv (OT).coaction x)
        (atPoint p.ofConv (OT).coaction y) = bT.toForm x y := by
  rw [Q.compactOppositeTypeCoefficient_coaction hC hB T]
  exact InvariantHermitianForm.compactInvariant_restrictCompact (r) (γK) (γ)
      (fun c ↦ Eq.symm (Q.compactLeviCoordinateConjugation_apply hreal c)) bT

/-- The section of the ACTUAL nilradical quotient fixed by the original
positive compact reference form. -/
def compactBottomLayerQuotientSection (bT : T.InvariantHermitianForm (γK))
    (hpos : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re) : (QT) →ₗ[ℂ] T.V :=
  hermitianQuotientSection bT.toForm (RT)
    (isCompl_hermitianOrthogonal_of_positive bT.toForm bT.hermitian hpos (RT))

/-- The SAME orthogonal section commutes with the actual algebraic Levi points. -/
theorem compactBottomLayerQuotientSection_atPoint
    (bT : T.InvariantHermitianForm (γK))
    (hpos : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re)
    (p : B →ₐ[ℂ] ℂ) (q : QT) :
    atPoint p (OT).coaction (Q.compactBottomLayerQuotientSection hC hB T hreal bT hpos q) =
      Q.compactBottomLayerQuotientSection hC hB T hreal bT hpos (atPoint p (cQT) q) := by
  exact RationalComodule.hermitianQuotientSection_atPoint
    (γ).coordinate (OT).coaction bT.toForm (RT) (cQT)
    (isCompl_hermitianOrthogonal_of_positive bT.toForm bT.hermitian hpos (RT))
    (fun p v ↦ Q.compactOppositeNilradicalCoinvariant_atPoint_mkQ hC hB (OT) p v)
    (Q.compactReference_invariant hC hB T hreal bT) p q

/-- Rational equivariance of the ACTUAL orthogonal section. -/
theorem compactBottomLayerQuotientSection_colinear
    (bT : T.InvariantHermitianForm (γK))
    (hpos : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re) :
    (Q.compactBottomLayerQuotientSection hC hB T hreal bT hpos).rTensor B ∘ₗ (cQT).coact =
      (OT).coaction.coact ∘ₗ Q.compactBottomLayerQuotientSection hC hB T hreal bT hpos := by
  apply colinear_of_algebraicPoints hB
  intro p q
  exact (Q.compactBottomLayerQuotientSection_atPoint hC hB T hreal bT hpos p q).symm

/-- The ALREADY DEFINED positive quotient reference form is invariant for
the actual compact Levi coaction and the original coordinate conjugation. -/
theorem compactBottomLayerQuotientReferenceForm_compactInvariant
    (bT : T.InvariantHermitianForm (γK))
    (hpos : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re)
    (p : WithConv (B →ₐ[ℂ] ℂ)) (q s : QT) :
    Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos
        (atPoint ((γ).coordinate.point p).ofConv (cQT) q) (atPoint p.ofConv (cQT) s) =
      Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos q s := by
  exact RationalComodule.hermitianQuotientForm_invariant
    (γ).coordinate (OT).coaction bT.toForm (RT) (cQT)
    (isCompl_hermitianOrthogonal_of_positive bT.toForm bT.hermitian hpos (RT))
    (fun p v ↦ Q.compactOppositeNilradicalCoinvariant_atPoint_mkQ hC hB (OT) p v)
    (Q.compactReference_invariant hC hB T hreal bT) p q s

end ClassicalFPP.ProperThetaStableParabolic
