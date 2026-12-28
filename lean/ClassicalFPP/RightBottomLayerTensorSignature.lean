import ClassicalFPP.RightBottomLayerTensorLift
import ClassicalFPP.TensorHermitianFactorization

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

private theorem sesquilinear_eq_of_real_diagonal_of_symm
    {V W U : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    (p : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hp : p.IsSymm)
    (q : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (hq : q.IsSymm)
    (f : V →ₗ[ℂ] W) (g : V →ₗ[ℂ] U) (a : ℝ)
    (h : ∀ v, (q (f v) (f v)).re = ((a : ℂ) * p (g v) (g v)).re)
    (x y : V) : q (f x) (f y) = (a : ℂ) * p (g x) (g y) := by
  let b := ((q.comp f).compl₂ f) - (a : ℂ) • ((p.comp g).compl₂ g)
  have hd (v : V) : b v v = 0 := by
    change q (f v) (f v) - (a : ℂ) * p (g v) (g v) = 0
    apply sub_eq_zero.mpr
    apply Complex.ext (h v)
    have hpi := Complex.conj_eq_iff_im.mp (hp.eq (g v) (g v))
    have hqi := Complex.conj_eq_iff_im.mp (hq.eq (f v) (f v))
    rw [hqi, Complex.mul_im, Complex.ofReal_im, hpi, mul_zero, zero_mul, add_zero]
  have hb := sesquilinear_eq_zero_of_diagonal b hd
  exact sub_eq_zero.mp (congrArg (fun k : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ => k x y) hb)

end ClassicalFPP


namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
  (Z : Representations.{u} Q.leviPair)
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  [EnoughProjectives (Representations.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC))]

local notation "UM" => StableSubmodule.asGK (Q.oppositeInducedCompactSubmodule hC Z)
local notation "BK" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin
  (Q.compactLiePairRestriction hC) (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC) Q.degree
local notation "OT" => Q.compactOppositeTypeCoefficient hC hB T
local notation "QT" => Q.CompactOppositeNilradicalCoinvariants hC hB (OT)
local instance rightTensorTypeFinite : FiniteDimensional ℂ (OT).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance rightTensorQuotientAddGroup : AddCommGroup (QT) := Submodule.Quotient.addCommGroup _
local instance rightTensorSourceAddGroup :
    AddCommGroup (Q.CompactOppositeDeterminantLeviSpace hC hB Z) := TensorProduct.addCommGroup
local notation "U" => Q.CompactOppositeDeterminantLeviSpace hC hB Z
local instance rightTensorQuotientCoaction : TauCeti.Comodule ℂ B (QT) :=
  Q.compactOppositeNilradicalCoinvariantCoaction hC hB
    (Q.compactOppositeTypeCoefficient hC hB T)
local instance rightTensorSourceCoaction : TauCeti.Comodule ℂ B (U) :=
  Q.compactOppositeDeterminantLeviCoaction hC hB Z
local instance rightTensorMultiplicityAddGroup :
    AddCommGroup (TauCeti.Comodule.Hom ℂ B (QT) (U)) :=
  Module.addCommMonoidToAddCommGroup ℂ

local notation "RK" => zuckermanDerived (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC) Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "M" => TauCeti.Comodule.Hom ℂ B (QT) (U)
local notation "ev" => evaluation (A := B) («U» := (QT)) (V := (U))

variable (hreal : P.AdjointDefinedOverReal)
  (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
  (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))
  (HA : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm
    (Q.ambientPairConjugation hreal))
  (bT : T.InvariantHermitianForm (P.compactLiePairConjugation hC hreal))
  (hpos : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re)

local notation "s" => Q.compactBottomLayerQuotientSection hC hB T hreal bT hpos
local notation "coefficientForm" => Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ
local notation "compactForm" => Q.compactBottomLayerSignedDerivedForm D hD hDfin S hS hSfin
  hC hB i₀ h₀ j₀ hj₀ Z hreal HA

local notation "X" => Q.rightCohomologicalInduction Q.degree Z
local notation "bottom" => Q.rightCohomologicalInductionBottomLayerMap hC Z hB
local notation "γP" => P.pairCoordinatesConjugation hreal
local notation "lift" => Q.compactBottomLayerLeviTensorLift D hD hDfin S hS hSfin
  hC hB i₀ h₀ j₀ hj₀ Z T hreal bT hpos

local notation "j" => Q.rightBottomLayerLeviTensorLift D hD hDfin S hS hSfin
  hC hB i₀ h₀ j₀ hj₀ Z T hreal bT hpos

/-- Agreement of the real diagonals on the canonical right bottom layer
gives agreement of the full tensor pairings. -/
theorem rightBottomLayer_pairing_on_leviTensor
    (E₀ : BK ≅ RK)
    (H : (X).InvariantHermitianForm γP)
    (hdiag : ∀ v : ((BK).obj (UM)).V,
      let y := linearMap (bottom) (linearMap (E₀.hom.app (UM)) v)
      (H.toForm y y).re = ((compactForm E₀) v v).re)
    (hconn : ∀ a : ℂ ⊗[ℝ] A₀, a * a = a → a = 0 ∨ a = 1)
    (hT : T.IsIrreducible)
    (hpair : Q.HasQuotientLeviBottomLayerPairing D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E₀ bT hpos)
    (x y : M ⊗[ℂ] (QT)) :
    H.toForm ((j E₀) x) ((j E₀) y) =
      ((Module.finrank ℂ (QT) : ℂ) / (Module.finrank ℂ T.V : ℂ)) *
        (coefficientForm) ((ev) x) ((ev) y) := by
  let a : ℝ := (Module.finrank ℂ (QT) : ℝ) / (Module.finrank ℂ T.V : ℝ)
  have ha : (a : ℂ) = (Module.finrank ℂ (QT) : ℂ) / (Module.finrank ℂ T.V : ℂ) := by
    simp only [a, Complex.ofReal_div, Complex.ofReal_natCast]
  have hs (c : ℂ) : (a : ℂ) * c =
      ((Module.finrank ℂ (QT) : ℂ) / (Module.finrank ℂ T.V : ℂ)) * c :=
    congrArg (fun r : ℂ ↦ r * c) ha
  have hd (z : M ⊗[ℂ] (QT)) :
      (H.toForm ((j E₀) z) ((j E₀) z)).re =
        ((a : ℂ) * (coefficientForm) ((ev) z) ((ev) z)).re := by
    have hz := Q.compactBottomLayer_pairing_on_leviTensor D hD hDfin S hS hSfin
      hC hB i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA bT hpos E₀ hconn hT hpair z z
    exact (hdiag ((lift) z)).trans (congrArg Complex.re (hz.trans (hs _).symm))
  have hxy := sesquilinear_eq_of_real_diagonal_of_symm (coefficientForm)
    (Q.compactBottomLayerCoefficientSourceForm_symm hC hB hreal Z φ bZ)
    H.toForm H.hermitian (j E₀) (ev) a hd x y
  exact hxy.trans (hs _)

end ClassicalFPP.ProperThetaStableParabolic
