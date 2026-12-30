import ClassicalFPP.BottomLayerInducingHighestWeight
import ClassicalFPP.RightBottomLayerIsometricEmbedding
import ClassicalFPP.RightBottomLayerHermitianDiagonal
import ClassicalFPP.CompactBottomLayerNormalizedRestriction
import ClassicalFPP.CompactQuotientLeviType
import ClassicalFPP.FullCompactTensorRange
import ClassicalFPP.DeterminantIsotypicUntwist

noncomputable section

open CategoryTheory Opposite Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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
  [pA : EnoughProjectives (Representations.{0} Q.ambientPair)]
  [pQ : EnoughProjectives (Representations.{0} (Q.compactOppositeParabolicPair hC hB))]
  [pL : EnoughProjectives (Representations.{0} (Q.compactLieAtLeviGroup hC))]

local notation "X" => Q.rightCohomologicalInduction Q.degree Z
local notation "γP" => P.pairCoordinatesConjugation hreal
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)

variable {d : CompactWeightData P}
  (C : BottomLayerCartan d Q)

include D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ pA pQ pL in
/-- For a prescribed pair of highest weights related by the noncompact
determinant shift, the full inducing isotypic space embeds isometrically
in the ambient isotypic space through the canonical right bottom layer.
One invariant Hermitian form serves for all such pairs of types. -/
theorem exists_rightBottomLayer_highestWeight_isometry
    [IsIso (Q.normalizedOppositeToCoinduced Z)]
    (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
    (hZ : bZ.toForm.Nondegenerate)
    (href : ∀ δ : CompactType A₀,
      ∃ p : (P.compactTypeGKModule hC δ).InvariantHermitianForm
          (P.compactLiePairConjugation hC hreal),
        ∀ v : (P.compactTypeGKModule hC δ).V, v ≠ 0 → 0 < (p.toForm v v).re) :
    ∃ H : (X).InvariantHermitianForm γP,
      ∀ (δ : CompactType A₀) (τ : LeviCompactType B) (μ ξ : C.Weight),
        d.IsHighestWeight δ μ → C.IsLeviHighestWeight τ ξ → μ = ξ + C.noncompactShift →
        ∃ j : τ.isotypic Z.coaction →ₗ[ℂ] δ.isotypic (X).coaction,
          Function.Injective j ∧
          (∀ v, (j v : (X).V) ∈ LinearMap.range
            (linearMap (Q.rightCohomologicalInductionBottomLayerMap hC Z hB))) ∧
          ∀ v w, H.toForm (j v : (X).V) (j w : (X).V) = bZ.toForm (v : Z.V) (w : Z.V) := by
  obtain ⟨HA, hcoeff, _⟩ := Q.exists_normalizedOppositeAlgebraicHermitian_with_counit Z hreal bZ
  let ε := Q.compactLeviOppositeDualDeterminant hC hB φ
  obtain ⟨E₀, hE₀⟩ := Q.exists_bernsteinZuckermanMiddle_compactCoefficientNatIso D hD hDfin
    S hS hSfin hC hB i₀ h₀ j₀ hj₀ ε
  obtain ⟨E, hE⟩ := Q.exists_bernsteinZuckermanMiddle_ambientNatIso D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ ε
  obtain ⟨H, hdiag⟩ := Q.exists_rightBottomLayerHermitian_real_diagonal
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal φ E₀ hE₀ E hE HA
  refine ⟨H, ?_⟩
  intro δ τ μ ξ hδ hτ hshift
  let T := P.compactTypeGKModule hC δ
  letI : FiniteDimensional ℂ T.V := inferInstanceAs (FiniteDimensional ℂ (Fin δ.dim → ℂ))
  obtain ⟨p, hp⟩ := href δ
  have hT : T.IsIrreducible := P.compactTypeGKModule_irreducible hC δ
  let g := compactLieInducedGenerator Q.oppositeParabolic
    (LieHom.comp (Representations.action (Q.normalizedLevi Z)) Q.oppositeLeviProjection)
  have hgen (v w : Z.V) : HA.toForm (g v) (g w) = bZ.toForm v w :=
    (hcoeff v (g w)).trans
      (congrArg (bZ.toForm v) (Q.comparisonCounit_generator (Q.normalizedLevi Z) w))
  have hpair := Q.quotientLeviBottomLayerPairing_of_normalizedRestriction D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA hgen E₀ hE₀ hT p
    (nondegenerate_of_diagonal_positive p.toForm hp) hp
  obtain ⟨j, hj, hbottom, htype, hform⟩ := Q.rightBottomLayer_isometricEmbedding_of_diagonal
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA p hp E₀ H hdiag
    C.ambientConnected hT hZ hpair
  let U := Q.CompactOppositeDeterminantLeviSpace hC hB Z
  obtain ⟨eZ, heZ⟩ := Q.exists_compactBottomLayerInducingIsotypicEquiv_evaluationRange
    hC hB Z C δ φ τ μ ξ hδ hτ hshift
  have hj' (v : τ.isotypic Z.coaction) : j (eZ v) ∈ δ.isotypic (X).coaction := by
    have hv := htype ⟨eZ v, rfl⟩
    have hr := range_homTensorEvaluation_eq_rationalEvaluation T ((ResK).obj X)
      (P.compactLiePair_full hC)
    have ht : T.coaction = δ.action := P.compactRationalModule_coaction hC δ.action
    have hx : ((ResK).obj X).coaction = (X).coaction :=
      inflate_coaction P.k.incl (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC) (X)
    rw [ht, hx] at hr
    have hδr := hr.trans (δ.evaluation_range (X).coaction)
    exact (congrArg (fun W : Submodule ℂ (X).V ↦ j (eZ v) ∈ W) hδr).mp hv
  let j' := j.comp eZ.toLinearMap
  refine ⟨j'.codRestrict _ hj', fun v w h ↦ eZ.injective (hj (congrArg Subtype.val h)),
    fun v ↦ hbottom ⟨eZ v, rfl⟩, fun v w ↦ ?_⟩
  change H.toForm (j (eZ v)) (j (eZ w)) = bZ.toForm (v : Z.V) (w : Z.V)
  let b := Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ
  exact (hform (eZ v) (eZ w)).trans ((congrArg₂ (fun x y : U ↦ b x y) (heZ v) (heZ w)).trans
    (Q.compactBottomLayerInducingIsotypicEquiv_form hC hB Z φ τ hreal bZ v w))

end ClassicalFPP.ProperThetaStableParabolic
