import SharedGK.Modules.Basic
import ClassicalFPP.CompactBottomLayerUniformPositive
import ClassicalFPP.RationalCompactAlgebraicPositivity
import ClassicalFPP.FullCompactTensorRange
import ClassicalFPP.RationalCompactGKModule
import ClassicalFPP.ComplexFixedPointSeparation

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 10000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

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
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
  (Z : Representations.{0} Q.leviPair) (hreal : P.AdjointDefinedOverReal)
  (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))
  [hProj : EnoughProjectives (Representations.{0} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (Representations.{0} (Q.compactLieAtLeviGroup hC))]

local notation "BK" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin
  (Q.compactLiePairRestriction hC) (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC) Q.degree
local notation "RK" => zuckermanDerived (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC)
  Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "UM" => StableSubmodule.asGK (Q.oppositeInducedCompactSubmodule hC Z)
local notation "γK" => P.compactLiePairConjugation hC hreal
local notation "K" => (γK).coordinate.fixedPointSubgroup

include hProj in
/-- Positivity on every compact type extends to the entire signed middle-degree
derived module when real algebraic points separate the real coordinate algebra
and each compact type has a positive invariant form. -/
theorem exists_signedDerivedForm_positive
    (hrealPoints : ∀ a b : A₀,
      (∀ p : A₀ →ₐ[ℝ] ℝ, p a = p b) → a = b)
    (hforms : ∀ τ : CompactType A₀,
      ∃ bT : (P.compactTypeGKModule hC τ).InvariantHermitianForm (γK),
        ∀ t : (P.compactTypeGKModule hC τ).V,
          t ≠ 0 → 0 < (bT.toForm t t).re)
    (hposZ : ∀ z : Z.V, z ≠ 0 → 0 < (bZ.toForm z z).re) :
    ∃ HA : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm
        (Q.ambientPairConjugation hreal),
      ∀ φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ,
        ∃ E : (BK) ≅ (RK),
          Q.IsMiddleCompactComparison D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀
            (Q.compactLeviOppositeDualDeterminant hC hB φ) E ∧
          ∀ y : ((BK).obj (UM)).V, y ≠ 0 →
            0 < ((Q.compactBottomLayerSignedDerivedForm D hD hDfin S hS hSfin
              hC hB i₀ h₀ j₀ hj₀ Z hreal HA E) y y).re := by
  obtain ⟨HA, hHA⟩ := Q.exists_uniform_compactBottomLayer_positive_on_range
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal bZ hposZ
  refine ⟨HA, fun φ ↦ ?_⟩
  obtain ⟨E, hE, hposRange⟩ := hHA φ
  refine ⟨E, hE, ?_⟩
  let X := ((BK).obj (UM))
  let ε : K →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ) := Subgroup.subtype _
  have hred : IsLinearlyReductive (ℂ ⊗[ℝ] A₀) :=
    CompactHecke.isLinearlyReductive_of_coalgebra_decomposition D hD i₀ h₀ hC
  have hfix : SeparatingPointFamily fun k : K ↦
      ((k : WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)).ofConv) := by
    exact complexFixedPointSubgroup_separating A₀ hrealPoints
  have href (τ : CompactType A₀) :
      ∃ p : (Fin τ.dim → ℂ) →ₗ⋆[ℂ] (Fin τ.dim → ℂ) →ₗ[ℂ] ℂ,
        p.IsSymm ∧
        (∀ k : K, ∀ v w,
          p (atPoint (ε k).ofConv τ.action v)
            (atPoint (ε k).ofConv τ.action w) = p v w) ∧
        ∀ v, v ≠ 0 → 0 < (p v v).re := by
    obtain ⟨bT, hposT⟩ := hforms τ
    refine ⟨bT.toForm, bT.hermitian, ?_, hposT⟩
    intro k v w
    have h := bT.compactInvariant (ε k) v w
    have hk : (γK).coordinate.point (ε k) = ε k := k.property
    rw [hk, P.compactRationalModule_coaction hC τ.action] at h
    exact h
  have hbinv (k : K) (v w : X.V) :
      (Q.compactBottomLayerSignedDerivedForm D hD hDfin S hS hSfin
        hC hB i₀ h₀ j₀ hj₀ Z hreal HA E)
          (atPoint (ε k).ofConv X.coaction v)
          (atPoint (ε k).ofConv X.coaction w) =
        (Q.compactBottomLayerSignedDerivedForm D hD hDfin S hS hSfin
          hC hB i₀ h₀ j₀ hj₀ Z hreal HA E) v w :=
    Q.compactBottomLayerSignedDerivedForm_compactInvariant D hD hDfin S hS hSfin
      hC hB i₀ h₀ j₀ hj₀ Z hreal HA E (ε k)
      ((γK).coordinate.fixedPointSubgroup_condition k) v w
  apply CompactType.positive_of_isotypic_positive ε hfix hred X.coaction href
    (Q.compactBottomLayerSignedDerivedForm D hD hDfin S hS hSfin
      hC hB i₀ h₀ j₀ hj₀ Z hreal HA E) hbinv
  intro τ y hy hne
  let T := P.compactTypeGKModule hC τ
  letI : FiniteDimensional ℂ T.V := inferInstanceAs (FiniteDimensional ℂ (Fin τ.dim → ℂ))
  letI : Nontrivial T.V := τ.simple.1
  obtain ⟨bT, hposT⟩ := hforms τ
  have hT : T.IsIrreducible := P.compactTypeGKModule_irreducible hC τ
  have hnd : bT.toForm.Nondegenerate := by
    constructor
    · intro t ht
      by_contra hne
      simpa only [ht t, Complex.zero_re, lt_self_iff_false] using hposT t hne
    · intro t ht
      by_contra hne
      simpa only [ht t, Complex.zero_re, lt_self_iff_false] using hposT t hne
  have hd : 0 < Module.finrank ℂ T.V := Module.finrank_pos
  have hy' : y ∈ LinearMap.range (homTensorEvaluation T X) := by
    have hr := Representations.range_homTensorEvaluation_eq_rationalEvaluation T X
      (P.compactLiePair_full hC)
    rw [hr]
    change letI : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) (Fin τ.dim → ℂ) := T.coaction
      letI : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) X.V := X.coaction
      y ∈ LinearMap.range (RationalComodule.evaluation
        (A := ℂ ⊗[ℝ] A₀) (U := Fin τ.dim → ℂ) (V := X.V))
    rw [show T.coaction = τ.action from P.compactRationalModule_coaction hC τ.action,
      τ.evaluation_range X.coaction]
    exact hy
  exact hposRange T hT bT hnd hposT hd y hy' hne

end ClassicalFPP.ProperThetaStableParabolic
