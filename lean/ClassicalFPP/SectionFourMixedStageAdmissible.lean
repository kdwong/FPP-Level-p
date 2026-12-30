import ClassicalFPP.SectionFourPlaneCompactPoints
import ClassicalFPP.SectionFourStageDecomposition

/-! The degree-two plane tensor, in the frame and associated flag of
Proposition 4.5, and its relative induction in the coarser Levi. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 240000
set_option maxRecDepth 2400

namespace ClassicalFPP.SectionFour
open RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n s : ℕ} (hs : 2 * s ≤ n)
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation:max "C" t:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate t)
local notation:max "r" t:arg => lemma47SplitCompactComplexRestriction t
local notation:max "L" t:arg => lemma47SplitLeviPair t

variable {l : Type} [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs) l} [P.Presentation]
    {Z : Representations.{0} P} {π : Fin s → l →ₗ⁅ℂ⁆ planeLie}
    (S : Finset (centralOrdinaryLineIndices (n := n) s))
    (R : OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ : Fin s ↦ 2) π
      (fun i : Fin s ↦ centralOrdinaryPlaneIsotropicCoordinate s hs (centralOrdinaryPairedAxis s hs i) i.isLt) (centralOrdinarySubsetSign s hs S))
    (d : Fin n → ℝ) (V : Representations.{0} (L d))
    (κ : ((C d) →ₐ[ℂ] ℂ) ≃ ((ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs) →ₐ[ℂ] ℂ))
    (E : Z.V ≃ₗ[ℂ] V.V)
    (hE : ∀ (q : C d →ₐ[ℂ] ℂ) z, E (atPoint (κ q) Z.coaction z) = atPoint q V.coaction (E z))

include R κ E hE in
/-- The point equivalence and the intertwining equivalence are precisely
the compact identifications in the mixed flag calculation. -/
theorem mixedAssociatedCoefficient_compactAdmissible : V.CompactAdmissible := by
  refine mixedPlaneCoefficient_compactAdmissible hs S R (X := V) E ?_
  intro p
  refine ⟨κ.symm p, fun z ↦ ?_⟩
  exact (congrArg (fun t ↦ E (atPoint t Z.coaction z)) (κ.apply_symm_apply p).symm).trans
    (hE (κ.symm p) z)

variable (c : Fin n → ℝ)
    (f : C c →ₐc[ℂ] C d) (hf : f.comp (r c) = r d)
    (hB : AlgebraicPointsSeparate (C d))
local notation "M" => splitStageNormalizedData d c f hf hB
local notation "ξ" => splitStageInnerParameter d c f hf hB (zeroPrincipalStageParameter d (fun _ ↦ 0))
local notation "U" => (((M).parameterFunctor ξ (splitStage_levi_preservesBracket c)).obj V)

include R κ E hE in
/-- The zero-parameter relative mixed induction has finite compact multiplicities. -/
theorem mixedPlaneStage_compactAdmissible : (U).CompactAdmissible :=
  mixedSplitStage_compactAdmissible d c f hf hB (fun _ ↦ 0) V
    (mixedAssociatedCoefficient_compactAdmissible hs S R d V κ E hE)

include R κ E hE in
/-- In particular the mixed decomposition requires only finite generation
and an invariant positive definite form on the relative induction. -/
theorem mixedPlaneStage_decomposition_of_unitary
    (τ : PairConjugation (L c)) (hu : (U).IsUnitarizable τ)
    (hg : letI := (U).envelopingModule
      Module.Finite (UniversalEnvelopingAlgebra ℂ (lemma47OriginalSplitLeviLie n c)) (U).V) :
    (U).HasFiniteIrreducibleSum :=
  mixedSplitStage_decomposition_of_unitary d c f hf hB V
    (mixedAssociatedCoefficient_compactAdmissible hs S R d V κ E hE) τ hu hg

end ClassicalFPP.SectionFour
