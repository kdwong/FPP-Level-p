import ClassicalFPP.RightBottomLayerTensorSignature
import ClassicalFPP.CompactBottomLayerTensorNondegenerate

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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
local instance rightEmbeddingTypeFinite : FiniteDimensional ℂ (OT).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance rightEmbeddingQuotientAddGroup : AddCommGroup (QT) := Submodule.Quotient.addCommGroup _
local instance rightEmbeddingSourceAddGroup :
    AddCommGroup (Q.CompactOppositeDeterminantLeviSpace hC hB Z) := TensorProduct.addCommGroup
local notation "U" => Q.CompactOppositeDeterminantLeviSpace hC hB Z
local instance rightEmbeddingQuotientCoaction : TauCeti.Comodule ℂ B (QT) :=
  Q.compactOppositeNilradicalCoinvariantCoaction hC hB
    (Q.compactOppositeTypeCoefficient hC hB T)
local instance rightEmbeddingSourceCoaction : TauCeti.Comodule ℂ B (U) :=
  Q.compactOppositeDeterminantLeviCoaction hC hB Z
local instance rightEmbeddingMultiplicityAddGroup :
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

local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)

/-- The right bottom layer contains an isometric image of the full Levi
coefficient isotypic space, with the positive ratio of trace
normalizations absorbed into the embedding. -/
theorem rightBottomLayer_isometricEmbedding_of_diagonal
    (E₀ : BK ≅ RK)
    (H : (X).InvariantHermitianForm γP)
    (hdiag : ∀ v : ((BK).obj (UM)).V,
      let y := linearMap (bottom) (linearMap (E₀.hom.app (UM)) v)
      (H.toForm y y).re = ((compactForm E₀) v v).re)
    (hconn : ∀ a : ℂ ⊗[ℝ] A₀, a * a = a → a = 0 ∨ a = 1)
    (hT : T.IsIrreducible) (hZ : bZ.toForm.Nondegenerate)
    (hpair : Q.HasQuotientLeviBottomLayerPairing D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E₀ bT hpos) :
    ∃ k : LinearMap.range (ev) →ₗ[ℂ] (X).V,
      Function.Injective k ∧
      LinearMap.range k ≤ LinearMap.range (linearMap (bottom)) ∧
      LinearMap.range k ≤ LinearMap.range (homTensorEvaluation T ((ResK).obj X)) ∧
      ∀ x y, H.toForm (k x) (k y) = (coefficientForm) x y := by
  let j₀' : M ⊗[ℂ] (QT) →ₗ[ℂ] (X).V := j E₀
  have hpair' := Q.rightBottomLayer_pairing_on_leviTensor D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA bT hpos E₀ H hdiag hconn hT hpair
  have hs := Q.compactType_nilradicalCoinvariants_simple_of_connected hC hB T hconn hT hreal bT hpos
  let : Nontrivial (QT) := hs.1
  let : Nontrivial T.V := hT.1
  let dq := Module.finrank ℂ (QT)
  let dt := Module.finrank ℂ T.V
  have hdq : 0 < dq := Module.finrank_pos
  have hdt : 0 < dt := Module.finrank_pos
  let r := Real.sqrt ((dt : ℝ) / (dq : ℝ))
  have hr : (r : ℂ) * (r : ℂ) * ((dq : ℂ) / (dt : ℂ)) = 1 := by
    have hr₀ : r * r * ((dq : ℝ) / (dt : ℝ)) = 1 := by
      have hq : (dq : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdq.ne'
      have ht : (dt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdt.ne'
      change Real.sqrt ((dt : ℝ) / (dq : ℝ)) * Real.sqrt ((dt : ℝ) / (dq : ℝ)) *
        ((dq : ℝ) / (dt : ℝ)) = 1
      rw [← pow_two, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      field_simp
    simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_one]
      using congrArg Complex.ofReal hr₀
  let k₀ : M ⊗[ℂ] (QT) →ₗ[ℂ] (X).V := (r : ℂ) • j₀'
  have hk (x y : M ⊗[ℂ] (QT)) :
      H.toForm (k₀ x) (k₀ y) = (coefficientForm) ((ev) x) ((ev) y) := by
    let p := (coefficientForm) ((ev) x) ((ev) y)
    change H.toForm ((r : ℂ) • j₀' x) ((r : ℂ) • j₀' y) = p
    have he : H.toForm ((r : ℂ) • j₀' x) ((r : ℂ) • j₀' y) =
        ((r : ℂ) * (r : ℂ)) * H.toForm (j₀' x) (j₀' y) := by
      simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, Complex.conj_ofReal, RingHom.id_apply]
      ring
    have hf : H.toForm (j₀' x) (j₀' y) = ((dq : ℂ) / (dt : ℂ)) * p := hpair' x y
    calc
      _ = ((r : ℂ) * (r : ℂ)) * H.toForm (j₀' x) (j₀' y) := he
      _ = ((r : ℂ) * (r : ℂ)) * (((dq : ℂ) / (dt : ℂ)) * p) :=
        congrArg (fun c : ℂ ↦ ((r : ℂ) * (r : ℂ)) * c) hf
      _ = _ := by rw [← mul_assoc, hr, one_mul]
  have hb := Q.compactBottomLayerCoefficientTensor_nondegenerate S hS
    hC hB j₀ hj₀ Z T hreal φ bZ bT hpos hconn hT hZ
  have hi : Function.Injective k₀ := by
    apply (injective_iff_map_eq_zero k₀).mpr
    intro x hx
    apply hb.1 x
    intro y
    change (coefficientForm) ((ev) x) ((ev) y) = 0
    calc
      _ = H.toForm (k₀ x) (k₀ y) := (hk x y).symm
      _ = H.toForm 0 (k₀ y) := congrArg (fun t : (X).V ↦ H.toForm t (k₀ y)) hx
      _ = 0 := by simp only [map_zero, LinearMap.zero_apply]
  let e := RationalComodule.evaluationEquiv (B := B) («U» := (QT)) (V := (U)) hB hs
  let k := k₀.comp e.symm.toLinearMap
  refine ⟨k, hi.comp e.symm.injective, ?_, ?_, fun x y ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (LinearMap.range (linearMap (bottom))).smul_mem _ ⟨_, rfl⟩
  · rintro _ ⟨x, rfl⟩
    have h := Q.rightBottomLayerLeviTensorLift_range_le_isotypic D hD hDfin S hS hSfin
      hC hB i₀ h₀ j₀ hj₀ Z T hreal bT hpos E₀
    exact (LinearMap.range (homTensorEvaluation T ((ResK).obj X))).smul_mem _
      (h ⟨e.symm x, rfl⟩)
  · have h (v : LinearMap.range (ev)) : (ev) (e.symm v) = v :=
      congrArg Subtype.val (e.apply_symm_apply v)
    exact (hk (e.symm x) (e.symm y)).trans
      (congrArg₂ (fun v w : U ↦ (coefficientForm) v w) (h x) (h y))

end ClassicalFPP.ProperThetaStableParabolic
