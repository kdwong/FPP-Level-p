import ClassicalFPP.BottomLayerInducingHighestWeight
import ClassicalFPP.RightBottomLayerTensorSurvival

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
shift, the full Levi isotypic space injects into the actual right bottom
layer in the specified compact type. -/
theorem exists_rightBottomLayer_highestWeight_embedding
    (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
    (hZ : bZ.toForm.Nondegenerate)
    (δ : CompactType A₀) (τ : LeviCompactType B) (μ ξ : C.Weight)
    (hδ : d.IsHighestWeight δ μ) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift)
    (p : (P.compactTypeGKModule hC δ).InvariantHermitianForm
      (P.compactLiePairConjugation hC hreal))
    (hp : ∀ v : (P.compactTypeGKModule hC δ).V, v ≠ 0 → 0 < (p.toForm v v).re) :
    ∃ j : τ.isotypic Z.coaction →ₗ[ℂ] δ.isotypic (X).coaction,
      Function.Injective j ∧
        ∀ v, (j v : (X).V) ∈ LinearMap.range
          (linearMap (Q.rightCohomologicalInductionBottomLayerMap hC Z hB)) := by
  obtain ⟨HA, hgen, _⟩ := Q.exists_normalizedOppositeAlgebraicHermitian_with_counit Z hreal bZ
  let ε := Q.compactLeviOppositeDualDeterminant hC hB φ
  obtain ⟨E₀, hE₀⟩ := Q.exists_bernsteinZuckermanMiddle_compactCoefficientNatIso D hD hDfin
    S hS hSfin hC hB i₀ h₀ j₀ hj₀ ε
  obtain ⟨E, hE⟩ := Q.exists_bernsteinZuckermanMiddle_ambientNatIso D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ ε
  let T := P.compactTypeGKModule hC δ
  let _ : FiniteDimensional ℂ T.V := inferInstanceAs (FiniteDimensional ℂ (Fin δ.dim → ℂ))
  have hT : T.IsIrreducible := P.compactTypeGKModule_irreducible hC δ
  let OT := Q.compactOppositeTypeCoefficient hC hB T
  let _ : FiniteDimensional ℂ OT.V := inferInstanceAs (FiniteDimensional ℂ T.V)
  let W := Q.CompactOppositeNilradicalCoinvariants hC hB OT
  let U := Q.CompactOppositeDeterminantLeviSpace hC hB Z
  let _ : AddCommGroup W := Submodule.Quotient.addCommGroup _
  let _ : AddCommGroup U := TensorProduct.addCommGroup
  let _ := Q.compactOppositeNilradicalCoinvariantCoaction hC hB OT
  let _ := Q.compactOppositeDeterminantLeviCoaction hC hB Z
  have hs := Q.compactType_nilradicalCoinvariants_simple_of_connected hC hB T C.ambientConnected
    hT hreal p hp
  let e := RationalComodule.evaluationEquiv (B := B) («U» := W) (V := U) hB hs
  obtain ⟨eZ, _⟩ := Q.exists_compactBottomLayerInducingIsotypicEquiv_evaluationRange
    hC hB Z C δ φ τ μ ξ hδ hτ hshift
  let j := Q.rightBottomLayerLeviTensorLift D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ Z T hreal p hp E₀
  have hj : Function.Injective j :=
    Q.rightBottomLayerLeviTensorLift_injective_of_counit D hD hDfin S hS hSfin
      hC hB i₀ h₀ j₀ hj₀ Z hreal T bZ p hp hZ C.ambientConnected hT φ HA hgen E₀ hE₀ E hE
  let k := j.comp (e.symm.toLinearMap.comp eZ.toLinearMap)
  have hk (v : τ.isotypic Z.coaction) : k v ∈ δ.isotypic (X).coaction := by
    have hr := Q.rightBottomLayerLeviTensorLift_range_le_isotypic D hD hDfin S hS hSfin
      hC hB i₀ h₀ j₀ hj₀ Z T hreal p hp E₀
    have h := range_homTensorEvaluation_eq_rationalEvaluation T ((ResK).obj X)
      (P.compactLiePair_full hC)
    have hX' : ((ResK).obj (X)).coaction = (X).coaction :=
      Representations.inflate_coaction P.k.incl (P.compactLiePair_inclusion hC)
        (P.compactLiePair_adjoint hC) (X)
    have hT' : T.coaction = δ.action := P.compactRationalModule_coaction hC δ.action
    have hev := congrArg₂
      (fun (σ : RationalRepresentation A₀ (Fin δ.dim → ℂ)) (ρ : RationalRepresentation A₀ (X).V) ↦
        LinearMap.range (@RationalComodule.evaluation (ℂ ⊗[ℝ] A₀)
          (Fin δ.dim → ℂ) (X).V _ _ _ _ _ _ σ ρ)) hT' hX'
    exact (congrArg (fun L : Submodule ℂ (X).V ↦ k v ∈ L)
      ((h.trans hev).trans (δ.evaluation_range (X).coaction))).mp (hr ⟨e.symm (eZ v), rfl⟩)
  let f := k.codRestrict _ hk
  refine ⟨f, ?_, fun v ↦ ⟨_, rfl⟩⟩
  intro v w he
  exact eZ.injective (e.symm.injective (hj (congrArg Subtype.val he)))

end ClassicalFPP.ProperThetaStableParabolic
