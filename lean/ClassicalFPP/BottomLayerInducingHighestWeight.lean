import ClassicalFPP.RightBottomLayerIsometricEmbedding
import ClassicalFPP.CompactBottomLayerNormalizedRestriction
import ClassicalFPP.CompactQuotientLeviType
import ClassicalFPP.FullCompactTensorRange
import ClassicalFPP.DeterminantIsotypicUntwist

noncomputable section

open CategoryTheory Opposite Langlands.RealCoveringGroups
open ClassicalFPP.GKModule ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Evaluation

universe u v

variable {B : Type u} [CommRing B] [HopfAlgebra ℂ B] (hB : AlgebraicPointsSeparate B)

include hB in
/-- A colinear equivalence from the evaluation domain to a compact
Levi type identifies the range of evaluation with its full isotypic space. -/
theorem range_evaluation_eq_levi_isotypic_of_equiv
    {U : Type v} {W : Type u} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (τ : LeviCompactType B) (c : TauCeti.Comodule ℂ B U) (d : TauCeti.Comodule ℂ B W)
    (e : U ≃ₗ[ℂ] (Fin τ.dim → ℂ))
    (he : e.toLinearMap.rTensor B ∘ₗ c.coact = τ.action.coact ∘ₗ e.toLinearMap) :
    letI := c
    letI := d
    LinearMap.range (RationalComodule.evaluation (A := B) («U» := U) (V := W)) =
      τ.isotypic d := by
  letI := c
  letI := d
  letI := τ.action
  let f : TauCeti.Comodule.Hom ℂ B U (Fin τ.dim → ℂ) := ⟨e.toLinearMap, he⟩
  have hi : e.symm.toLinearMap.rTensor B ∘ₗ τ.action.coact =
      c.coact ∘ₗ e.symm.toLinearMap := by
    apply colinear_of_algebraicPoints hB
    intro p v
    have h := atPoint_natural p e.toLinearMap he (e.symm v)
    change atPoint p τ.action (e (e.symm v)) = e (atPoint p c (e.symm v)) at h
    rw [e.apply_symm_apply] at h
    change e.symm (atPoint p τ.action v) = atPoint p c (e.symm v)
    exact (congrArg e.symm h).trans (e.symm_apply_apply _)
  let g : TauCeti.Comodule.Hom ℂ B (Fin τ.dim → ℂ) U := ⟨e.symm.toLinearMap, hi⟩
  rw [RationalComodule.range_evaluation]
  unfold LeviCompactType.isotypic
  apply le_antisymm
  · refine iSup_le fun m ↦ ?_
    rintro _ ⟨v, rfl⟩
    apply le_iSup (fun n : TauCeti.Comodule.Hom ℂ B (Fin τ.dim → ℂ) W ↦
      LinearMap.range n.toLinearMap) (m.comp g)
    refine ⟨e v, ?_⟩
    exact congrArg m (e.symm_apply_apply v)
  · refine iSup_le fun m ↦ ?_
    rintro _ ⟨v, rfl⟩
    apply le_iSup (fun n : TauCeti.Comodule.Hom ℂ B U W ↦ LinearMap.range n.toLinearMap) (m.comp f)
    refine ⟨e.symm v, ?_⟩
    exact congrArg m (e.apply_symm_apply v)

end Evaluation

variable {A₀ B g₀ ι κ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
  (Z : GKModule.{0} Q.leviPair) (hreal : P.AdjointDefinedOverReal)
  (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))
  [pA : EnoughProjectives (GKModule.{0} Q.ambientPair)]
  [pQ : EnoughProjectives (GKModule.{0} (Q.compactOppositeParabolicPair hC hB))]
  [pL : EnoughProjectives (GKModule.{0} (Q.compactLieAtLeviGroup hC))]

local notation "X" => Q.rightCohomologicalInduction Q.degree Z
local notation "γP" => P.pairCoordinatesConjugation hreal
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)

variable {d : CompactWeightData P}
  (C : BottomLayerCartan d Q)

section InducingIsotypic

variable (δ : CompactType A₀)

local notation "T" => P.compactTypeGKModule hC δ
local notation "OT" => Q.compactOppositeTypeCoefficient hC hB T
local notation "W" => Q.CompactOppositeNilradicalCoinvariants hC hB OT
local notation "U" => Q.CompactOppositeDeterminantLeviSpace hC hB Z

local instance inducingIsotypicTypeFinite : FiniteDimensional ℂ (T).V :=
  inferInstanceAs (FiniteDimensional ℂ (Fin δ.dim → ℂ))
local instance inducingIsotypicQuotientGroup : AddCommGroup (W) := Submodule.Quotient.addCommGroup _
local instance inducingIsotypicTensorGroup : AddCommGroup (U) := TensorProduct.addCommGroup
local instance inducingIsotypicQuotientCoaction : TauCeti.Comodule ℂ B (W) :=
  Q.compactOppositeNilradicalCoinvariantCoaction hC hB OT
local instance inducingIsotypicTensorCoaction : TauCeti.Comodule ℂ B (U) :=
  Q.compactOppositeDeterminantLeviCoaction hC hB Z

local notation "c" => Q.compactOppositeNilradicalCoinvariantCoaction hC hB OT
local notation "d₁" => Q.compactOppositeDeterminantLeviCoaction hC hB Z
local notation "ev" => RationalComodule.evaluation (A := B) («U» := (W)) (V := (U))

omit pA pQ pL in
/-- The coefficient evaluation for an ambient compact type of the
shifted highest weight has range canonically equivalent to the original
Levi isotypic space. -/
theorem exists_compactBottomLayerInducingIsotypicEquiv_evaluationRange
    (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
    (τ : LeviCompactType B) (μ ξ : C.Weight)
    (hδ : d.IsHighestWeight δ μ) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift) :
    ∃ eZ : τ.isotypic Z.coaction ≃ₗ[ℂ] LinearMap.range (ev),
      ∀ v : τ.isotypic Z.coaction,
        (eZ v : U) = (Q.compactBottomLayerInducingIsotypicEquiv hC hB Z φ τ v : U) := by
  let σ := characterTwistLeviType (Q.noncompactDeterminantCharacter hC hB) τ
  let h := C.compactType_nilradical_equiv_determinantTwist δ μ hδ τ ξ hτ hshift
  let e := Classical.choose h
  have he := Classical.choose_spec h
  have hcoeff : LinearMap.range (ev) = σ.isotypic (d₁) :=
    range_evaluation_eq_levi_isotypic_of_equiv hB σ c d₁ e he
  let f := Q.compactBottomLayerInducingIsotypicEquiv hC hB Z φ τ
  let g := LinearEquiv.ofEq _ _ hcoeff.symm
  refine ⟨f.trans g, ?_⟩
  intro v
  change (g (f v) : U) = (f v : U)
  rfl

end InducingIsotypic

end ClassicalFPP.ProperThetaStableParabolic
