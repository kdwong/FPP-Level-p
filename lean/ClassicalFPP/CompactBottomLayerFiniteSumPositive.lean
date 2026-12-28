import ClassicalFPP.CompactBottomLayerActualPairingPositive
import ClassicalFPP.PairHomTensorEvaluation
import ClassicalFPP.IsotypicFormPositivity

noncomputable section

set_option maxHeartbeats 10000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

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
  (hreal : P.AdjointDefinedOverReal)
  (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
  (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))
  (HA : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm
    (Q.ambientPairConjugation hreal))

local notation "γK" => P.compactLiePairConjugation hC hreal
local notation "r" => Q.compactLiePairRestriction hC
local notation "hK" => P.compactLiePair_preservesBracket hC
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "UM" => StableSubmodule.asGK (Q.oppositeInducedCompactSubmodule hC Z)
local notation "HU" => Q.oppositeInducedCompactHermitianForm hC Z hreal HA
local notation "bH" => InvariantHermitianForm.toDualMorphism HU hB hM
local notation "BK" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin r hK hM Q.degree
local notation "RK" => zuckermanDerived hK hM Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "γ" => Q.compactLieAtLeviGroupConjugation hC hreal
local notation "ℓC" => CompactHecke.localUnit D hD (Singleton.singleton i₀)
local notation "hℓC" => CompactHecke.integralAtTrivial_left D hD i₀ h₀
local notation "hℓC₁" => CompactHecke.integralAtTrivial_one D hD i₀ h₀
local notation "ℓ" => CompactHecke.localUnit S hS (Singleton.singleton j₀)
local notation "hℓ" => CompactHecke.integralAtTrivial_left S hS j₀ hj₀
local notation "hℓ₁" => CompactHecke.integralAtTrivial_one S hS j₀ hj₀
local notation "η" => Representations.hermitianInductionComparison r hK hM γK hC γ hB
  (fun _ ↦ rfl) (fun c ↦ Eq.symm (Q.compactLeviCoordinateConjugation_apply hreal c))
  (PairHecke.bernsteinCompletedAdjunction D hD hDfin S hS hSfin r hK hM)
  (PairHecke.completedRestrictionDualIso D hD hDfin S hS hSfin r hK hM hC hB)
local notation "δ" => PairHecke.derivedHermitianComparisonNatIso D hD hDfin S hS hSfin r hK hM
  γK hC γ hB ℓC hℓC hℓC₁ ℓ hℓ hℓ₁ η Q.degree
local notation "formMap" => PairHecke.bernsteinDerivedFormMap D hD hDfin S hS hSfin
  r hK hM γK hC γ hB
local notation "OT" => Q.compactOppositeTypeCoefficient hC hB T
local notation "QT" => Q.CompactOppositeNilradicalCoinvariants hC hB OT
local notation "U" => Q.CompactOppositeDeterminantLeviSpace hC hB Z
local notation "Phi" => Q.compactBottomLayer_compactHomIsoLeviHom hC hB T Z
  S hS j₀ hj₀ D hD hDfin hSfin i₀ h₀ ℓ hℓ hℓ₁

local instance compactFiniteSumQuotientCoaction : TauCeti.Comodule ℂ B (QT) :=
  Q.compactOppositeNilradicalCoinvariantCoaction hC hB OT
local instance compactFiniteSumSourceCoaction : TauCeti.Comodule ℂ B (U) :=
  Q.compactOppositeDeterminantLeviCoaction hC hB Z
local notation "M" => TauCeti.Comodule.Hom ℂ B (QT) (U)
local instance compactFiniteSumMultiplicityAddGroup : AddCommGroup (M) :=
  Module.addCommMonoidToAddCommGroup ℂ

variable [EnoughProjectives (Representations.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC))]

/-- Evaluation of the actual Levi multiplicity tensor in the derived module. -/
def compactBottomLayerLeviTensorEvaluation :
    (M) ⊗[ℂ] T.V →ₗ[ℂ] ((BK).obj (UM)).V :=
  homTensorEvaluationAfter T ((BK).obj (UM)) (Phi).inv.hom

@[simp] theorem compactBottomLayerLeviTensorEvaluation_tmul (m : M) (t : T.V) :
    Q.compactBottomLayerLeviTensorEvaluation D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ Z T (m ⊗ₜ[ℂ] t) =
        linearMap ((Phi).inv m) t := rfl

/-- The fixed-sign Hermitian form transported by the actual derived comparison. -/
def compactBottomLayerSignedDerivedForm (E : (BK) ≅ (RK)) :
    ((BK).obj (UM)).V →ₗ⋆[ℂ] ((BK).obj (UM)).V →ₗ[ℂ] ℂ :=
  (((hermitianCohomologySign Q.degree : ℤ) : ℂ) •
    ((restrictedHermitianFunctorEvaluation ((BK).obj (UM)) γK hC hK).comp
      (linearMap ((formMap) E δ bH))).flip)

/-- The signed derived pairing is invariant under every compact point fixed
by the prescribed conjugation. -/
theorem compactBottomLayerSignedDerivedForm_compactInvariant
    (E : (BK) ≅ (RK))
    (p : WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))
    (hp : (γK).coordinate.point p = p)
    (v w : ((BK).obj (UM)).V) :
    (Q.compactBottomLayerSignedDerivedForm D hD hDfin S hS hSfin
      hC hB i₀ h₀ j₀ hj₀ Z hreal HA E)
        (atPoint p.ofConv ((BK).obj (UM)).coaction v)
        (atPoint p.ofConv ((BK).obj (UM)).coaction w) =
      (Q.compactBottomLayerSignedDerivedForm D hD hDfin S hS hSfin
        hC hB i₀ h₀ j₀ hj₀ Z hreal HA E) v w := by
  have h := restrictedHermitianFunctorEvaluation_compact ((BK).obj (UM))
    γK hC hK ((formMap) E δ bH) p v w
  rw [hp] at h
  exact congrArg (fun z : ℂ ↦ (((hermitianCohomologySign Q.degree : ℤ) : ℂ) • z)) h

local notation "e" => Q.compactBottomLayerLeviTensorEvaluation D hD hDfin S hS hSfin
  hC hB i₀ h₀ j₀ hj₀ Z T
local notation "K" => Q.compactBottomLayerSignedDerivedForm D hD hDfin S hS hSfin
  hC hB i₀ h₀ j₀ hj₀ Z hreal HA

/-- The full two-variable bottom-layer pairing on pure Levi tensors. -/
theorem compactBottomLayerSignedDerivedForm_factorization
    (E : (BK) ≅ (RK))
    (bT : T.InvariantHermitianForm γK)
    (hposT : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re)
    (hpair : Q.HasQuotientLeviBottomLayerPairing D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E bT hposT)
    (m n : M) (t u : T.V) :
    (K E) ((e) (m ⊗ₜ[ℂ] t)) ((e) (n ⊗ₜ[ℂ] u)) =
      (Q.compactBottomLayerLeviMultiplicityForm hC hB Z T hreal φ bZ bT hposT
        m n / (Module.finrank ℂ T.V : ℂ)) * bT.toForm t u := by
  have h := Q.normalizedBottomLayerQuotientPairing_multiplicityForm
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E bT hposT
    hpair ((Phi).inv n) ((Phi).inv m) u t
  simp only [compactBottomLayerSignedDerivedForm, compactBottomLayerLeviTensorEvaluation_tmul,
    LinearMap.smul_apply, LinearMap.flip_apply, LinearMap.comp_apply] at *
  have hPhi (x : M) : (Phi).hom ((Phi).inv x) = x := by
    simpa using Iso.inv_hom_id_apply (Phi) x
  have hB_eq :
      Q.compactBottomLayerLeviMultiplicityForm hC hB Z T hreal φ bZ bT hposT
          ((Phi).hom ((Phi).inv n)) ((Phi).hom ((Phi).inv m)) =
        Q.compactBottomLayerLeviMultiplicityForm hC hB Z T hreal φ bZ bT hposT n m := by
    exact congrArg₂ (fun x y : M ↦
      Q.compactBottomLayerLeviMultiplicityForm hC hB Z T hreal φ bZ bT hposT x y)
      (hPhi n) (hPhi m)
  have h' := h.trans (congrArg (fun z : ℂ ↦ hermitianCohomologySign Q.degree •
    ((conj z / (Module.finrank ℂ T.V : ℂ)) * bT.toForm t u)) hB_eq)
  have hsym := (Q.compactBottomLayerLeviMultiplicityForm_symm
    hC hB Z T hreal φ bZ bT hposT).eq n m
  have hunit (c : ℂ) :
      (((hermitianCohomologySign Q.degree : ℤ) : ℂ) • c) =
        hermitianCohomologySign Q.degree • c := by
    simp [Units.smul_def]
  have hcancel (z : ℂ) :
      hermitianCohomologySign Q.degree •
        (hermitianCohomologySign Q.degree • z) = z := by
    rw [smul_smul, hermitianCohomologySign_mul_self, one_smul]
  let c : ℂ := restrictedHermitianFunctorEvaluation ((BK).obj (UM)) γK hC hK
    (linearMap ((formMap) E δ bH) (linearMap ((Phi).inv n) u))
    (linearMap ((Phi).inv m) t)
  change (((hermitianCohomologySign Q.degree : ℤ) : ℂ) • c) = _
  have hc : c = hermitianCohomologySign Q.degree •
      ((conj (Q.compactBottomLayerLeviMultiplicityForm hC hB Z T hreal φ
        bZ bT hposT n m) / (Module.finrank ℂ T.V : ℂ)) * bT.toForm t u) := h'
  calc
    _ = hermitianCohomologySign Q.degree • c := hunit c
    _ = hermitianCohomologySign Q.degree •
        (hermitianCohomologySign Q.degree •
          ((conj (Q.compactBottomLayerLeviMultiplicityForm hC hB Z T hreal φ
            bZ bT hposT n m) / (Module.finrank ℂ T.V : ℂ)) * bT.toForm t u)) :=
      congrArg (hermitianCohomologySign Q.degree • ·) hc
    _ = (conj (Q.compactBottomLayerLeviMultiplicityForm hC hB Z T hreal φ
          bZ bT hposT n m) / (Module.finrank ℂ T.V : ℂ)) * bT.toForm t u :=
      hcancel _
    _ = _ := congrArg (fun z : ℂ ↦
      (z / (Module.finrank ℂ T.V : ℂ)) * bT.toForm t u) hsym

/-- Positivity holds on arbitrary finite sums in the actual compact
bottom-layer image, after the same fixed cohomological sign. -/
theorem compactBottomLayerSignedDerivedForm_positive_on_range
    (E : (BK) ≅ (RK))
    (bT : T.InvariantHermitianForm γK)
    (hposT : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re)
    (hpair : Q.HasQuotientLeviBottomLayerPairing D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E bT hposT)
    (hposZ : ∀ z : Z.V, z ≠ 0 → 0 < (bZ.toForm z z).re)
    (hd : 0 < Module.finrank ℂ T.V) :
    ∀ y ∈ LinearMap.range (e), y ≠ 0 → 0 < ((K E) y y).re := by
  exact ClassicalFPP.positive_on_tensorEvaluation_range
    bT.toForm
    (Q.compactBottomLayerLeviMultiplicityForm hC hB Z T hreal φ bZ bT hposT)
    (K E) (e) (Module.finrank ℂ T.V)
    (Q.compactBottomLayerSignedDerivedForm_factorization D hD hDfin S hS hSfin
      hC hB i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E bT hposT hpair)
    bT.hermitian hposT hd
    (Q.compactBottomLayerLeviMultiplicityForm_positive_general hC hB Z T hreal φ
      bZ bT hposT hposZ)

end ClassicalFPP.ProperThetaStableParabolic
