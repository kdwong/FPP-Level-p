import ClassicalFPP.AmbientBottomLayerImagePositive
import ClassicalFPP.PairInvariantHermitianDual
import ClassicalFPP.GoodRangeCohomologicalHermitian

noncomputable section

open CategoryTheory Opposite Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

variable {A₀ B g₀ ι κ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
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
  (Z : Representations.{0} Q.leviPair) (hreal : P.AdjointDefinedOverReal)
  (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))
  [EnoughProjectives (Representations.{0} Q.ambientPair)]
  [EnoughProjectives (Representations.{0} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (Representations.{0} (Q.compactLieAtLeviGroup hC))]

local notation "γP" => P.pairCoordinatesConjugation hreal
local notation "γQ" => Q.ambientPairConjugation hreal
local notation "BP" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin
  Q.compactPairRestriction P.preservesBracket Q.ambient_preservesBracket Q.degree
local notation "RP" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "ℓA" => CompactHecke.localUnit D hD (Singleton.singleton i₀)
local notation "ℓB" => CompactHecke.localUnit S hS (Singleton.singleton j₀)
local notation "δP" => PairHecke.derivedHermitianComparisonNatIso D hD hDfin S hS hSfin
  Q.compactPairRestriction P.preservesBracket Q.ambient_preservesBracket
  γP hC γQ hB ℓA
  (CompactHecke.integralAtTrivial_left D hD i₀ h₀)
  (CompactHecke.integralAtTrivial_one D hD i₀ h₀)
  ℓB (CompactHecke.integralAtTrivial_left S hS j₀ hj₀)
  (CompactHecke.integralAtTrivial_one S hS j₀ hj₀)
  (Representations.hermitianInductionComparison Q.compactPairRestriction
    P.preservesBracket Q.ambient_preservesBracket γP hC γQ hB
    (fun _ ↦ rfl) (fun a ↦ Eq.symm (Q.compactLeviCoordinateConjugation_apply hreal a))
    (PairHecke.bernsteinCompletedAdjunction D hD hDfin S hS hSfin
      Q.compactPairRestriction P.preservesBracket Q.ambient_preservesBracket)
    (PairHecke.completedRestrictionDualIso D hD hDfin S hS hSfin
      Q.compactPairRestriction P.preservesBracket Q.ambient_preservesBracket hC hB))
  Q.degree
local notation "FP" => PairHecke.bernsteinDerivedFormMap D hD hDfin S hS hSfin
  Q.compactPairRestriction P.preservesBracket Q.ambient_preservesBracket γP hC γQ hB
local notation "HP" => restrictedHermitianDualFunctor γP hC P.preservesBracket

include D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ in
/-- The signed derived pairing gives an invariant Hermitian form positive on
the actual right bottom-layer image. -/
theorem exists_rightBottomLayerHermitian_positive
    [IsIso (Q.normalizedOppositeToCoinduced Z)]
    (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
    (hrealPoints : ∀ a b : A₀,
      (∀ p : A₀ →ₐ[ℝ] ℝ, p a = p b) → a = b)
    (hforms : ∀ τ : CompactType A₀,
      ∃ bT : (P.compactTypeGKModule hC τ).InvariantHermitianForm
          (P.compactLiePairConjugation hC hreal),
        ∀ t : (P.compactTypeGKModule hC τ).V,
          t ≠ 0 → 0 < (bT.toForm t t).re)
    (hposZ : ∀ z : Z.V, z ≠ 0 → 0 < (bZ.toForm z z).re) :
    ∃ H : (Q.rightCohomologicalInduction Q.degree Z).InvariantHermitianForm γP,
      ∀ y ∈ LinearMap.range
          (linearMap (Q.rightCohomologicalInductionBottomLayerMap hC Z hB)),
        y ≠ 0 → 0 < (H.toForm y y).re := by
  obtain ⟨HA, E, hpos⟩ :=
    Q.exists_rightBottomLayerImage_positive D hD hDfin S hS hSfin
      hC hB i₀ h₀ j₀ hj₀ Z hreal bZ φ hrealPoints hforms hposZ
  let I := Q.oppositeInducedPair (Q.normalizedLevi Z)
  let X := Q.rightCohomologicalInduction Q.degree Z
  let T : (BP).obj I ≅ X :=
    E.app I ≪≫ (RP).mapIso (asIso (Q.normalizedOppositeToCoinduced Z))
  let fL := FP E δP (HA.toDualMorphism hB Q.ambient_preservesBracket)
  let sgn : ℂ := ((hermitianCohomologySign Q.degree : ℤ) : ℂ)
  let fR : X ⟶ (HP).obj (op X) :=
    sgn • (T.inv ≫ fL ≫ (HP).map T.inv.op)
  obtain ⟨H, hdiag⟩ := X.exists_invariantHermitianForm_real_diagonal
    γP hC P.preservesBracket fR
  refine ⟨H, ?_⟩
  intro y hy hne
  have he : restrictedHermitianEvaluation X γP hC P.preservesBracket
      (linearMap fR y) y =
      sgn • restrictedHermitianEvaluation ((BP).obj I) γP hC P.preservesBracket
        (linearMap fL (linearMap T.inv y)) (linearMap T.inv y) := by
    simp only [fR, linearMap_smul, LinearMap.smul_apply, map_smul,
      linearMap_comp, LinearMap.comp_apply]
    exact congrArg (fun z : ℂ ↦ sgn • z)
      (restrictedHermitianDualFunctor_evaluation γP hC P.preservesBracket
        T.inv _ y)
  have hmatch := (hdiag y).trans (congrArg Complex.re he)
  exact hmatch.symm ▸ hpos y hy hne

include D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ in
/-- In the weakly good range, an admissible irreducible unitary Levi module
induces an invariant Hermitian form positive on the actual bottom-layer image. -/
theorem exists_rightBottomLayerHermitian_positive_of_weaklyGood
    (hHC : Z.IsHarishChandra) (hZ : Z.IsIrreducible)
    (lam : Module.Dual ℂ Q.C.h)
    (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
    (hrealPoints : ∀ a b : A₀,
      (∀ p : A₀ →ₐ[ℝ] ℝ, p a = p b) → a = b)
    (hforms : ∀ τ : CompactType A₀,
      ∃ bT : (P.compactTypeGKModule hC τ).InvariantHermitianForm
          (P.compactLiePairConjugation hC hreal),
        ∀ t : (P.compactTypeGKModule hC τ).V,
          t ≠ 0 → 0 < (bT.toForm t t).re)
    (hposZ : ∀ z : Z.V, z ≠ 0 → 0 < (bZ.toForm z z).re) :
    ∃ H : (Q.rightCohomologicalInduction Q.degree Z).InvariantHermitianForm γP,
      ∀ y ∈ LinearMap.range
          (linearMap (Q.rightCohomologicalInductionBottomLayerMap hC Z hB)),
        y ≠ 0 → 0 < (H.toForm y y).re := by
  have hb : bZ.toForm.Nondegenerate := by
    constructor
    · intro z hz
      by_contra hne
      simpa only [hz z, Complex.zero_re, lt_self_iff_false] using hposZ z hne
    · intro z hz
      by_contra hne
      simpa only [hz z, Complex.zero_re, lt_self_iff_false] using hposZ z hne
  have hZfin := Z.finite_compactHom hHC
  letI : IsIso (Q.normalizedOppositeToCoinduced Z) :=
    Q.normalizedOppositeToCoinduced_isIso_of_finiteMultiplicity
      hreal hC hB S hS hSfin j₀ hj₀ Z hZfin bZ hb hZ lam hgood hχ
  exact Q.exists_rightBottomLayerHermitian_positive D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ Z hreal bZ φ hrealPoints hforms hposZ

end ClassicalFPP.ProperThetaStableParabolic
