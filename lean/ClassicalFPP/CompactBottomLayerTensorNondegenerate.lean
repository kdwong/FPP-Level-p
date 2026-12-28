import ClassicalFPP.CompactBottomLayerSignature

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
  (Z : Representations.{u} Q.leviPair)
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  [EnoughProjectives (Representations.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC))]

local notation "OT" => Q.compactOppositeTypeCoefficient hC hB T
local notation "QT" => Q.CompactOppositeNilradicalCoinvariants hC hB (OT)
local instance compactNondegenerateTypeFinite : FiniteDimensional ℂ (OT).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance compactNondegenerateQuotientAddGroup : AddCommGroup (QT) := Submodule.Quotient.addCommGroup _
local instance compactNondegenerateSourceAddGroup :
    AddCommGroup (Q.CompactOppositeDeterminantLeviSpace hC hB Z) := TensorProduct.addCommGroup
local notation "U" => Q.CompactOppositeDeterminantLeviSpace hC hB Z
local instance compactNondegenerateQuotientCoaction : TauCeti.Comodule ℂ B (QT) :=
  Q.compactOppositeNilradicalCoinvariantCoaction hC hB
    (Q.compactOppositeTypeCoefficient hC hB T)
local instance compactNondegenerateSourceCoaction : TauCeti.Comodule ℂ B (U) :=
  Q.compactOppositeDeterminantLeviCoaction hC hB Z
local instance compactNondegenerateMultiplicityAddGroup :
    AddCommGroup (TauCeti.Comodule.Hom ℂ B (QT) (U)) :=
  Module.addCommMonoidToAddCommGroup ℂ

local notation "M" => TauCeti.Comodule.Hom ℂ B (QT) (U)
local notation "ev" => evaluation (A := B) («U» := (QT)) (V := (U))

variable (hreal : P.AdjointDefinedOverReal)
  (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
  (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))
  (bT : T.InvariantHermitianForm (P.compactLiePairConjugation hC hreal))
  (hpos : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re)

local notation "coefficientForm" => Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ
include S hS j₀ hj₀ bT hpos in
set_option maxHeartbeats 500000 in
/-- A nondegenerate inducing form gives a nondegenerate pairing on the
tensor of the Levi multiplicity space with its simple compact type. -/
theorem compactBottomLayerCoefficientTensor_nondegenerate
    (hconn : ∀ a : ℂ ⊗[ℝ] A₀, a * a = a → a = 0 ∨ a = 1)
    (hT : T.IsIrreducible) (hZ : bZ.toForm.Nondegenerate) :
    (((coefficientForm).comp (ev)).compl₂ (ev)).Nondegenerate := by
  have hs := Q.compactType_nilradicalCoinvariants_simple_of_connected hC hB T hconn hT
    hreal bT hpos
  let : Nontrivial (QT) := hs.1
  let B₀ := Q.compactBottomLayerLeviMultiplicityForm hC hB Z T hreal φ bZ bT hpos
  let H₀ := Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos
  let d : ℂ := Module.finrank ℂ (QT)
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) («M» := (QT))).ne'
  have hB₀ : B₀.Nondegenerate :=
    Q.compactBottomLayerLeviMultiplicityForm_nondegenerate_of_nondegenerate
      S hS hC hB j₀ hj₀ Z T hreal φ bZ bT hpos hconn hT hZ
  have hleft := separatingLeft_of_tensor_pairing B₀ hB₀.1 H₀
    (Q.compactBottomLayerQuotientReferenceForm_symm hC hB T hreal bT hpos)
    (Q.compactBottomLayerQuotientReferenceForm_positive hC hB T hreal bT hpos)
    (coefficientForm) (ev) d⁻¹ (inv_ne_zero hd) (fun m n v w ↦ by
      have h := Q.compactBottomLayerLeviIsotypic_pairing hC hB Z T hreal φ bZ hconn hT
        bT hpos m n v w
      change _ = (B₀ m n / d) * H₀ v w at h
      exact h.trans (congrArg (fun c : ℂ ↦ c * H₀ v w)
        ((div_eq_mul_inv _ _).trans (mul_comm _ _))))
  have hsym : (((coefficientForm).comp (ev)).compl₂ (ev)).IsSymm :=
    ⟨fun x y ↦ (Q.compactBottomLayerCoefficientSourceForm_symm hC hB hreal Z φ bZ).eq
      ((ev) x) ((ev) y)⟩
  exact ⟨hleft, fun x hx ↦ hleft x (fun y ↦ hsym.eq_iff.mp (hx y))⟩

end ClassicalFPP.ProperThetaStableParabolic
