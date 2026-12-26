import ClassicalFPP.SectionFiveQuaternionicPositiveSummands
import ClassicalFPP.SectionFiveQuaternionicEvaluationProjectors
import ClassicalFPP.SectionFiveQuaternionicZeroStageEvaluation
import ClassicalFPP.SectionFiveQuaternionicStagedEvaluationMaps
import ClassicalFPP.SectionFiveQuaternionicZeroStageTransport
import ClassicalFPP.SectionFiveQuaternionicCoordinateTransportLinear
import ClassicalFPP.SectionFiveQuaternionicCoordinateComparison
import ClassicalFPP.SectionFiveQuaternionicPositiveStages
import ClassicalFPP.SectionFiveQuaternionicFamilyTransport
import ClassicalFPP.SectionFiveQuaternionicFamilyParabolic
import ClassicalFPP.CorestrictionTensor
import ClassicalFPP.SectionFiveExchangeHighestCasimir
import ClassicalFPP.SectionFiveQuaternionicMovingReference
import ClassicalFPP.SectionFiveQuaternionicOrdinaryTensorFactorAction
import ClassicalFPP.SectionFiveQuaternionicOrdinaryFiniteMultiplicity
import ClassicalFPP.SectionFiveQuaternionicCompactRealPair
import ClassicalFPP.SectionFiveExchangeReverseFibre
import ClassicalFPP.SectionFiveExchangeLowestFrobenius
import ClassicalFPP.SectionFiveExchangeOrderedCasimir
import ClassicalFPP.SectionFiveQuaternionicEndLineCorrection
import ClassicalFPP.SectionFiveQuaternionicSelectedDeformation
import ClassicalFPP.SectionFiveQuaternionicProposition52
import ClassicalFPP.SectionFiveQuaternionicMovingActionCore
import ClassicalFPP.SectionThreeAlgebraicDeformation
import ClassicalFPP.SectionThreeSelectedQuotientForm
import ClassicalFPP.SectionFiveQuaternionicKnappSteinInput
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCanonicalLevi
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactPointSeparation
import ClassicalFPP.SectionFiveQuaternionicOrdinaryMatrixTrace
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCoefficientInduction
import ClassicalFPP.SectionFiveExchangeSignedDegree
import ClassicalFPP.SectionFiveExchangeComplementCartan
import ClassicalFPP.SectionFiveExchangeAmbientCore
import ClassicalFPP.SectionFiveQuaternionicFirstEndCore
import ClassicalFPP.SectionFiveQuaternionicEndFrobeniusTypes
import ClassicalFPP.SectionFiveQuaternionicDefiningIrreducible
import ClassicalFPP.SectionFiveQuaternionicCompactFactorPoints
import ClassicalFPP.SectionFiveQuaternionicCompactness
import ClassicalFPP.SectionFiveQuaternionicProductDecompositionAllRanks
import ClassicalFPP.SectionFiveQuaternionicFactorHighestAllRanks
import ClassicalFPP.SectionFiveQuaternionicFrobeniusDetectingFactor
import ClassicalFPP.SectionFiveQuaternionicOrdinarySymplecticAction
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactProductIntertwiners
import ClassicalFPP.SectionFiveQuaternionicOrdinaryRestriction
import ClassicalFPP.SectionFiveQuaternionicUntwistedHighestLift
import ClassicalFPP.SectionFiveQuaternionicLocalFrobeniusRestriction
import ClassicalFPP.SectionFiveQuaternionicDetectedLocalTypes
import ClassicalFPP.RationalKillingFixed
import ClassicalFPP.RationalCompactGKModule
import TauCeti.Algebra.Lie.Sl2.Classification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylWeightMultiplicity
import ClassicalFPP.SymplecticFiniteDiagonalKilling
import ClassicalFPP.SectionFourLemma47ParabolicTangent
import ClassicalFPP.OrdinaryInductionKernelTrace
import ClassicalFPP.OrdinaryInductionStages
import ClassicalFPP.SectionFourContentStagesRelativeData
import ClassicalFPP.SectionFourFilteredDeterminant
import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.SectionFourSplitFlagCrossings
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.Rev
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Group.End
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Module
import ClassicalFPP.TensorColinearFactor
import ClassicalFPP.SectionFiveInductionMultiplicity
/-! The residual family in the proof of Proposition 5.3.
The selected quotient forms come from the positive images. The dimension
argument uses the selected-image rank theorem of Section 4. At an exchange
wall the return to the lowest row is given by the explicit highest vector
and its nonzero partial trace. The application of the deformation theorem and the ambient
compact neighbour are treated separately.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open AlgebraicGeometry Scheme Langlands.AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj BigOperators Quaternion DirectSum

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
  TauCeti.GeneralLinear.coordinateHopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "Ray" => Set.Ici (0 : ℝ)
local notation "v₀" => (⟨0, by simp⟩ : Ray)
local notation "v₁" => (⟨1, by norm_num⟩ : Ray)
local notation "R[" r "]" => quaternionicCompactCoordinateAlgebra r
local notation "K[" r "]" => points ℝ (Spec (CommRingCat.of R[r])) ℝ

private local instance deformationPointTopology (r : ℕ) : TopologicalSpace K[r] :=
  realPointsTopology (Spec (CommRingCat.of R[r]))
private local instance deformationPointTopologicalGroup (r : ℕ) : IsTopologicalGroup K[r] :=
  realPoints_isTopologicalGroup (G := Spec (CommRingCat.of R[r]))
private local instance deformationPointT2 (r : ℕ) : T2Space K[r] :=
  realPoints_t2Space (Spec (CommRingCat.of R[r]))
private local instance deformationPointCompact (r : ℕ) : CompactSpace K[r] :=
  compactSpace_quaternionicCompactRealPoints r
private local instance deformationProductMeasurable (r t : ℕ) : MeasurableSpace (K[r] × K[t]) :=
  borel _
private local instance deformationProductBorel (r t : ℕ) : BorelSpace (K[r] × K[t]) := ⟨rfl⟩
private local instance deformationDomainGroup
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (N : Subrepresentation ρ) : AddCommGroup N.toSubmodule :=
  Submodule.addCommGroup (R := ℂ) N.toSubmodule

set_option maxHeartbeats 145000000 in
/-- For the original lowest type of Proposition 5.2, injectivity of the complementary
intertwiner on the detecting type implies the selected deformation property. -/
theorem quaternionicResidualSelectedFamily_of_chamberInjectivity
    (hChamber : ∀ n m : ℕ,
      let s := n + 1
      let g₀ := quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))
      let g := ℂ ⊗[ℝ] g₀
      let globalCoordinates := ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
      ∀ (lam : Weight s) (hlam : Antitone lam)
      (F : QuaternionicDeformationParameters s m lam) (hs : 0 < s)
      (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
      (hδ : (originalQuaternionicCompactWeightData (s + m) s).IsHighestWeight δ
        (originalQuaternionicRowWeight (s + m) s (0 : Weight (s + m)) lam))
      (σ : Fin s ⊕ Fin s)
      (hAdmissible : Antitone (minusculeShift lam σ) ∧ ∀ i, 0 ≤ minusculeShift lam σ i)
      (hDetectingShiftCases : (minusculeShiftDegree σ = -1 ∧ ∃ i ∈ F.moving, lam i = 1) ∨
        (minusculeShiftDegree σ = 1 ∧ ∀ i ∈ F.moving, lam i = 0))
      (τ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
      (hτweight : (originalQuaternionicCompactWeightData (s + m) s).IsHighestWeight τ
        (originalQuaternionicCompactWeightEquiv (s + m) s
          (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin (s + m))),
            minusculeRowWeight (fun j ↦ (lam j : ℂ)) + minusculeSignedWeight σ))),
      let chamberFamily := quaternionicChamberStandardFamily s m lam F.exponentsAt
      let ζ := OrdinaryInduction.splitDiagonalWeights (R := ℝ)
        (fun i : Fin s ↦ if i ∈ F.moving then 1 else 0)
      ∀ (KS : AlgebraicKnappSteinFamily chamberFamily)
      (hKScomposition : ∀ v a b c, KS.regular v a b → KS.regular v b c → KS.regular v a c)
      (hKSforward : ∀ v a b,
          (∀ p q : Fin s ⊕ Fin s,
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading a) p <
              OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading a) q →
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading b) q <
              OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading b) p →
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt v) p ≤
              OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt v) q) →
          KS.regular v a b)
      (hKSlocality : QuaternionicKnappSteinRankOneLocality s m lam F.exponentsAt KS)
      (positiveChamber leviOpposite : QuaternionicOrdinaryChamber s)
      (hPositiveBackward : ∀ (t : Ray) (b : QuaternionicOrdinaryChamber s),
          KS.regular t.val b (quaternionicOppositeChamber s positiveChamber))
      (hLeviRemainingActive : ∀ (p q : Fin s ⊕ Fin s)
          (hpq : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
            (quaternionicChamberGrading leviOpposite) p <
              OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading leviOpposite) q)
          (hqp : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
            (quaternionicChamberGrading (quaternionicOppositeChamber s positiveChamber)) q <
              OrdinaryInduction.splitDiagonalWeights (R := ℝ)
                (quaternionicChamberGrading (quaternionicOppositeChamber s positiveChamber)) p),
          ζ p < ζ q)
      (hChamberEvaluationInjective : ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
          (u : Ray) (a : QuaternionicOrdinaryChamber s) (c : TauCeti.Comodule ℂ globalCoordinates V),
          letI := c
          letI := (chamberFamily u.val a).coaction
          ∀ (f g : TauCeti.Comodule.Hom ℂ globalCoordinates V (chamberFamily u.val a).V),
            (∀ z, quaternionicChamberEvaluation s m lam (F.exponentsAt u.val) a (f z) =
              quaternionicChamberEvaluation s m lam (F.exponentsAt u.val) a (g z)) → f = g)
      (hChamberLowestMultiplicity : ∀ (v : ℝ) (a : QuaternionicOrdinaryChamber s),
          letI := δ.action
          letI := (chamberFamily v a).coaction
          Module.finrank ℂ (TauCeti.Comodule.Hom ℂ globalCoordinates
            (Fin δ.dim → ℂ) (chamberFamily v a).V) = 1)
      (hRootLowestNonzero : ∀ (u : Ray) (a b : QuaternionicOrdinaryChamber s)
          (h : KS.regular u.val a b),
          letI := δ.action
          letI := (chamberFamily u.val a).coaction
          letI := (chamberFamily u.val b).coaction
          ∃ f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily u.val a).V,
            (GKModule.toComoduleHom (GKModule.morphism_intertwines
              (KS.operator u.val a b h))).comp f ≠ 0),
      ∀ (t : Ray),
          letI := τ.action
          letI := (chamberFamily t.val leviOpposite).coaction
          letI := (chamberFamily t.val (quaternionicOppositeChamber s positiveChamber)).coaction
          Function.Injective (RationalComodule.postcompose (U := Fin τ.dim → ℂ)
            (GKModule.toComoduleHom (GKModule.morphism_intertwines
              (KS.operator t.val leviOpposite (quaternionicOppositeChamber s positiveChamber)
                (hPositiveBackward t _))))))
    (s m : ℕ) (lam : Weight s) (hlam : Antitone lam)
    (F : QuaternionicDeformationParameters s m lam) (hs : 0 < s)
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (hδ : (originalQuaternionicCompactWeightData (s + m) s).IsHighestWeight δ
      (originalQuaternionicRowWeight (s + m) s (0 : Weight (s + m)) lam))
    (hlowest : ∀ x : Fin s → ℝ,
      letI := δ.action
      let S := quaternionicResidualOrdinaryStandardModule s m lam x
      letI := S.coaction
      (originalQuaternionicCompactWeightData (s + m) s).IsLowest S.coaction δ ∧
        Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ]
          quaternionicCompactProductCoordinateAlgebra (s + m) s)
          (Fin δ.dim → ℂ) S.V) = 1) :
    ∃ (σ : Fin s ⊕ Fin s)
      (τ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s)),
      ((∃ R, σ = .inr R ∧ lam R = 1 ∧ ∀ j, R < j → lam j ≠ 1) ∨
       (∃ R, σ = .inl R ∧ lam R = 0 ∧ ∀ j, j < R → lam j ≠ 0)) ∧
      (originalQuaternionicCompactWeightData (s + m) s).IsHighestWeight τ
        (originalQuaternionicCompactWeightEquiv (s + m) s
          (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin (s + m))),
           minusculeRowWeight (fun j ↦ (lam j : ℂ)) + minusculeSignedWeight σ)) ∧
      (originalQuaternionicCompactWeightData (s + m) s).IsNeighbor δ τ ∧
      Nonempty (QuaternionicSelectedDeformation s m lam F δ τ) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, s = n + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  refine (quaternionicResidualOrdinaryStandard_exists_detecting_symmetric_family
    n m δ lam hlam hδ F).elim fun E hTransport ↦ ?_
  refine hTransport.2.2.elim fun π hAction ↦ ?_
  refine hAction.2.2.2.elim fun B hForm ↦ ?_
  have hE := hTransport.1
  have hπ := hAction.1
  have hAffine := hAction.2.1
  have hBsymm := hForm.1
  have hBpositive := hForm.2.1
  have hBinvariant := hForm.2.2.1
  have hDirection := hForm.2.2.2.1
  have hFamily := hForm.2.2.2.2
  refine hFamily.1.elim fun J hJ ↦ ?_
  have hMultiplicity := hFamily.2.1
  refine hFamily.2.2.1.elim fun j hj ↦ ?_
  refine (hFamily.2.2.2 j hj).elim fun σ hShift ↦ ?_
  have hAdmissible := hShift.1
  have hCanonical := hShift.2.1
  refine hShift.2.2.elim fun τ hNeighbor ↦ ?_
  have hτweight := hNeighbor.1
  have hτneighbor := hNeighbor.2.1
  refine hNeighbor.2.2.elim fun Y hY ↦ ?_
  refine hY.elim fun u hu ↦ ?_
  refine hu.elim fun detectingVector hDetects ↦ ?_
  have hChoice :
      ((∃ R, σ = .inr R ∧ lam R = 1 ∧ ∀ j, R < j → lam j ≠ 1) ∨
       (∃ R, σ = .inl R ∧ lam R = 0 ∧ ∀ j, j < R → lam j ≠ 0)) ∧
      ((minusculeShiftDegree σ = -1 ∧ ∃ i ∈ F.moving, lam i = 1) ∨
       (minusculeShiftDegree σ = 1 ∧ ∀ i ∈ F.moving, lam i = 0)) := by
    by_cases hOne : ∃ i ∈ F.moving, lam i = 1
    · rw [if_pos hOne] at hCanonical
      refine ⟨Or.inl hCanonical, Or.inl ⟨?_, hOne⟩⟩
      obtain ⟨R, hσ, _⟩ := hCanonical
      rw [hσ]
      rfl
    · rw [if_neg hOne] at hCanonical
      refine ⟨Or.inr hCanonical, Or.inr ⟨?_, ?_⟩⟩
      · obtain ⟨R, hσ, _⟩ := hCanonical
        rw [hσ]
        rfl
      · intro i hi
        have hdeg := F.moving_degree i hi
        have hne : lam i ≠ 1 := fun h ↦ hOne ⟨i, hi, h⟩
        omega
  have hDetectingShiftCases := hChoice.2
  have hSelected : Nonempty
      (QuaternionicSelectedDeformation (n + 1) m lam F δ τ) := by
    -- Use the same rank expression as the induction-in-stages theorem.
    -- This avoids reducing the whole induced module to compare its indices.
    let T v := quaternionicResidualOrdinaryStandardModule (n + 1) m lam (F.exponentsAt v)
    let g₀ := quaternionicSymplecticRealLie (signaturePlaneSign (Fin (n + 1 + m)) (Fin (n + 1)))
    let g := ℂ ⊗[ℝ] g₀
    let κ := productPointHom R[n + 1 + m] R[n + 1]
      (CompactRealPoints.pointHom R[n + 1 + m]) (CompactRealPoints.pointHom R[n + 1])
    let ρ := (pointRepresentation (T 0).coaction).comp κ
    let «μ» := (pointRepresentation δ.action).comp κ
    let ν := (pointRepresentation τ.action).comp κ
    let «γ» t := (pointRepresentation (J t).coaction).comp κ
    have hsep : SeparatingPointFamily (B := ℂ ⊗[ℝ] (R[n + 1 + m] ⊗[ℝ] R[n + 1])) (fun k ↦ (κ k).ofConv) :=
      (quaternionicCompactPair_real_points (n + 1 + m) (n + 1)).1
    have hcont : ∀ a, Continuous (fun k ↦ (κ k).ofConv a) :=
      continuous_productPointHom R[n + 1 + m] R[n + 1] _ _
        (CompactRealPoints.continuous_evaluation R[n + 1 + m])
        (CompactRealPoints.continuous_evaluation R[n + 1])
    have hred : IsLinearlyReductive.{0}
        (ℂ ⊗[ℝ] (R[n + 1 + m] ⊗[ℝ] R[n + 1])) :=
      CompactHecke.isLinearlyReductive_of_compactPoints
        (C := ℂ ⊗[ℝ] (R[n + 1 + m] ⊗[ℝ] R[n + 1])) (K := K[n + 1 + m] × K[n + 1])
        κ hcont (fun a b h ↦ hsep a b h)
    have hCompactSemisimple {V : Type} [AddCommGroup V] [Module ℂ V]
        (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] (R[n + 1 + m] ⊗[ℝ] R[n + 1])) V) :=
      @restriction_semisimple (ℂ ⊗[ℝ] (R[n + 1 + m] ⊗[ℝ] R[n + 1])) V _ _ _ _
        (K[n + 1 + m] × K[n + 1]) _ κ hsep hred c
    letI := hCompactSemisimple (T 0).coaction
    letI := @restriction_irreducible (ℂ ⊗[ℝ] (R[n + 1 + m] ⊗[ℝ] R[n + 1])) (Fin δ.dim → ℂ) _ _ _ _ (K[n + 1 + m] × K[n + 1]) _ κ hsep δ.action δ.simple
    letI := @restriction_irreducible (ℂ ⊗[ℝ] (R[n + 1 + m] ⊗[ℝ] R[n + 1])) (Fin τ.dim → ℂ) _ _ _ _ (K[n + 1 + m] × K[n + 1]) _ κ hsep τ.action τ.simple
    obtain ⟨pμ, hpμ, hiμ, hposμ⟩ :=
      exists_positive_invariant_form_of_compactPoints κ hcont δ.action
    obtain ⟨pν, hpν, hiν, hposν⟩ :=
      exists_positive_invariant_form_of_compactPoints κ hcont τ.action
    obtain ⟨KS, hKScomposition, hKSforward, hKSfixed, hKSduality, hKSpositive,
      ⟨hKScompact, hKSsubquotients⟩, hKSlocality⟩ :=
      quaternionicOrdinary_normalized_knappStein_family (n + 1) m lam F.exponentsAt
    let chamberFamily := quaternionicChamberStandardFamily (n + 1) m lam F.exponentsAt
    have hIdentity (v : ℝ) : chamberFamily v (quaternionicIdentityChamber (n + 1)) = T v := by
      have hx : quaternionicChamberExponents (quaternionicIdentityChamber (n + 1)) (F.exponentsAt v) =
          F.exponentsAt v := by
        funext i
        simp [quaternionicIdentityChamber, quaternionicChamberExponents]
      exact congrArg (quaternionicResidualOrdinaryStandardModule (n + 1) m lam) hx
    have hLowestInChamber (v : ℝ) (a : QuaternionicOrdinaryChamber (n + 1)) :
        (originalQuaternionicCompactWeightData (n + 1 + m) (n + 1)).IsLowest (chamberFamily v a).coaction δ := by
      obtain ⟨jC, hjC⟩ := hKScompact v (quaternionicIdentityChamber (n + 1)) a
      apply (isLowest_iff_of_bijectiveRationalHom
        (originalQuaternionicCompactWeightData (n + 1 + m) (n + 1))
        (chamberFamily v (quaternionicIdentityChamber (n + 1))).coaction (chamberFamily v a).coaction jC hjC δ).mp
      exact (congrArg (fun M : GKModule.{0}
        (originalQuaternionicSymplecticCartanPair (n + 1 + m) (n + 1)).pairCoordinates ↦
          (originalQuaternionicCompactWeightData (n + 1 + m) (n + 1)).IsLowest M.coaction δ)
            (hIdentity v)).mpr (hlowest (F.exponentsAt v)).1
    have hSelectedInChamber (v : ℝ) (a : QuaternionicOrdinaryChamber (n + 1)) :
        GKModule.IsSubquotient (J v) (chamberFamily v a) := by
      apply (hKSsubquotients v (quaternionicIdentityChamber (n + 1)) a (J v) (hJ v).1).mp
      exact (congrArg (GKModule.IsSubquotient (J v)) (hIdentity v)).mpr (hJ v).2.2.1
    have hRayOrder (t : Ray) (i j : Fin (n + 1)) :
        F.exponentsAt t.val i ≤ F.exponentsAt t.val j ↔
          F.exponentsAt 0 i ≤ F.exponentsAt 0 j := by
      by_cases hi : i ∈ F.moving <;> by_cases hj : j ∈ F.moving
      · rw [F.exponentsAt_moving t.val hi, F.exponentsAt_moving t.val hj,
          F.exponentsAt_moving 0 hi, F.exponentsAt_moving 0 hj]
        constructor <;> intro h <;> linarith
      · exact iff_of_false
          (not_le_of_gt (F.moving_above_fixed t.property hi hj))
          (not_le_of_gt (F.moving_above_fixed (v := 0) le_rfl hi hj))
      · exact iff_of_true
          (le_of_lt (F.moving_above_fixed t.property hj hi))
          (le_of_lt (F.moving_above_fixed (v := 0) le_rfl hj hi))
      · rw [F.exponentsAt_fixed t.val hi, F.exponentsAt_fixed t.val hj,
          F.exponentsAt_fixed 0 hi, F.exponentsAt_fixed 0 hj]
    have hPositiveChamber :
        ∃ a : QuaternionicOrdinaryChamber (n + 1), (∀ i, a.2 i = 1) ∧ ∀ t : Ray,
          (∀ i, 0 ≤ quaternionicChamberExponents a (F.exponentsAt t.val) i) ∧
          Monotone (quaternionicChamberExponents a (F.exponentsAt t.val)) := by
      let p := Tuple.sort (F.exponentsAt 0)
      refine ⟨(p.symm, fun _ ↦ 1), (fun _ ↦ rfl), fun t ↦ ⟨?_, ?_⟩⟩
      · intro i
        simpa [quaternionicChamberExponents] using F.exponentsAt_nonnegative t.property (p i)
      · intro i j hij
        have h₀ : F.exponentsAt 0 (p i) ≤ F.exponentsAt 0 (p j) :=
          Tuple.monotone_sort (F.exponentsAt 0) hij
        simpa [quaternionicChamberExponents] using (hRayOrder t (p i) (p j)).mpr h₀
    have hRayZero (t : Ray) (i : Fin (n + 1)) :
        F.exponentsAt t.val i = 0 ↔ F.exponentsAt 0 i = 0 := by
      by_cases hi : i ∈ F.moving
      · have hpos : 0 < F.exponents i :=
          lt_of_le_of_lt F.cutoff_nonnegative (F.moving_gt_cutoff hi)
        rw [F.exponentsAt_moving t.val hi, F.exponentsAt_moving 0 hi]
        exact iff_of_false (ne_of_gt (add_pos_of_pos_of_nonneg hpos t.property))
          (ne_of_gt (add_pos_of_pos_of_nonneg hpos le_rfl))
      · rw [F.exponentsAt_fixed t.val hi, F.exponentsAt_fixed 0 hi]
    let rayBase (v : ℝ) : Option (Fin (n + 1)) → ℝ
      | none => 0
      | some i => F.exponentsAt v i
    have hRayBaseNonnegative (t : Ray) (i : Option (Fin (n + 1))) : 0 ≤ rayBase t.val i := by
      cases i with
      | none => exact le_rfl
      | some i => exact F.exponentsAt_nonnegative t.property i
    have hRayBaseZero (t : Ray) (i : Option (Fin (n + 1))) : rayBase t.val i = 0 ↔ rayBase 0 i = 0 := by
      cases i with
      | none => rfl
      | some i => exact hRayZero t i
    have hRayBaseOrder (t : Ray) (i j : Option (Fin (n + 1))) :
        rayBase t.val i ≤ rayBase t.val j ↔ rayBase 0 i ≤ rayBase 0 j := by
      cases i with
      | none =>
        exact iff_of_true (hRayBaseNonnegative t j) (hRayBaseNonnegative v₀ j)
      | some i =>
        cases j with
        | none =>
          constructor
          · intro h
            have hz : rayBase t.val (some i) = 0 :=
              le_antisymm h (hRayBaseNonnegative t (some i))
            exact le_of_eq ((hRayBaseZero t (some i)).mp hz)
          · intro h
            have hz : rayBase 0 (some i) = 0 :=
              le_antisymm h (hRayBaseNonnegative v₀ (some i))
            exact le_of_eq ((hRayBaseZero t (some i)).mpr hz)
        | some j => exact hRayOrder t i j
    have hNonnegativeOpposite {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
        u ≤ -v ↔ u = 0 ∧ v = 0 := by
      constructor
      · intro h
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨rfl, rfl⟩
        norm_num
    have hRaySignedOrder (t : Ray) (i j : Option (Fin (n + 1)) ⊕ Option (Fin (n + 1))) :
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (rayBase t.val) i ≤
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) (rayBase t.val) j ↔
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) (rayBase 0) i ≤
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) (rayBase 0) j := by
      rcases i with i | i <;> rcases j with j | j
      · exact hRayBaseOrder t i j
      · change rayBase t.val i ≤ -rayBase t.val j ↔ rayBase 0 i ≤ -rayBase 0 j
        rw [hNonnegativeOpposite (hRayBaseNonnegative t i) (hRayBaseNonnegative t j),
          hNonnegativeOpposite (hRayBaseNonnegative v₀ i) (hRayBaseNonnegative v₀ j),
          hRayBaseZero, hRayBaseZero]
      · change -rayBase t.val i ≤ rayBase t.val j ↔ -rayBase 0 i ≤ rayBase 0 j
        exact iff_of_true (by linarith [hRayBaseNonnegative t i, hRayBaseNonnegative t j])
          (by linarith [hRayBaseNonnegative v₀ i, hRayBaseNonnegative v₀ j])
      · simpa only [OrdinaryInduction.splitDiagonalWeights, Algebra.algebraMap_self, RingHom.id_apply, Sum.elim_inr, neg_le_neg_iff]
          using hRayBaseOrder t j i
    obtain ⟨positiveChamber, hPositiveSigns, hPositiveChamber⟩ := hPositiveChamber
    have hPositiveGrading (i : Fin (n + 1)) : quaternionicChamberGrading positiveChamber i =
        ((positiveChamber.1 i).val : ℝ) + 1 := by
      simp [quaternionicChamberGrading, hPositiveSigns]
    have hPositiveExponent (t : Ray) (i : Fin (n + 1)) :
        quaternionicChamberExponents positiveChamber (F.exponentsAt t.val)
          (positiveChamber.1 i) = F.exponentsAt t.val i := by
      simp [quaternionicChamberExponents, hPositiveSigns]
    have hPositiveOrdered (t : Ray) (i j : Fin (n + 1))
        (hij : quaternionicChamberGrading positiveChamber i <
          quaternionicChamberGrading positiveChamber j) :
        F.exponentsAt t.val i ≤ F.exponentsAt t.val j := by
      rw [hPositiveGrading, hPositiveGrading] at hij
      have hval : ((positiveChamber.1 i).val : ℝ) ≤ ((positiveChamber.1 j).val : ℝ) := by linarith
      have hnat : (positiveChamber.1 i).val ≤ (positiveChamber.1 j).val := by exact_mod_cast hval
      have h := (hPositiveChamber t).2 (show positiveChamber.1 i ≤ positiveChamber.1 j from hnat)
      rwa [hPositiveExponent, hPositiveExponent] at h
    have hPositiveRootOrdered (t : Ray) (i j : Fin (n + 1) ⊕ Fin (n + 1))
        (hij : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (quaternionicChamberGrading positiveChamber) i <
            OrdinaryInduction.splitDiagonalWeights (R := ℝ)
              (quaternionicChamberGrading positiveChamber) j) :
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt t.val) i ≤
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt t.val) j := by
      rcases i with i | i <;> rcases j with j | j
      all_goals
        simp only [OrdinaryInduction.splitDiagonalWeights, Algebra.algebraMap_self, RingHom.id_apply, Sum.elim_inl, Sum.elim_inr] at hij ⊢
      · exact hPositiveOrdered t i j hij
      · rw [hPositiveGrading, hPositiveGrading] at hij
        have hi : (0 : ℝ) ≤ (positiveChamber.1 i).val := Nat.cast_nonneg _
        have hj : (0 : ℝ) ≤ (positiveChamber.1 j).val := Nat.cast_nonneg _
        linarith
      · exact (neg_nonpos.mpr (F.exponentsAt_nonnegative t.property i)).trans
          (F.exponentsAt_nonnegative t.property j)
      · exact neg_le_neg (hPositiveOrdered t j i (neg_lt_neg_iff.mp hij))
    have hOppositeGrading (a : QuaternionicOrdinaryChamber (n + 1)) :
        quaternionicChamberGrading (quaternionicOppositeChamber (n + 1) a) =
          -quaternionicChamberGrading a := by
      funext i
      simp [quaternionicOppositeChamber, quaternionicChamberGrading,
        Units.val_neg, Int.cast_neg, neg_mul]
    have hPositiveForward (t : Ray) (b : QuaternionicOrdinaryChamber (n + 1)) :
        KS.regular t.val positiveChamber b :=
      hKSforward t.val positiveChamber b (fun i j hij _ ↦ hPositiveRootOrdered t i j hij)
    have hPositiveBackward (t : Ray) (b : QuaternionicOrdinaryChamber (n + 1)) :
        KS.regular t.val b (quaternionicOppositeChamber (n + 1) positiveChamber) := by
      apply hKSforward
      intro i j _ hij
      have hNeg (u : Fin (n + 1) ⊕ Fin (n + 1)) :
          OrdinaryInduction.splitDiagonalWeights (R := ℝ)
            (quaternionicChamberGrading (quaternionicOppositeChamber (n + 1) positiveChamber)) u =
              -OrdinaryInduction.splitDiagonalWeights (R := ℝ)
                (quaternionicChamberGrading positiveChamber) u := by
        rw [hOppositeGrading]
        cases u <;> simp [OrdinaryInduction.splitDiagonalWeights]
      rw [hNeg, hNeg] at hij
      exact hPositiveRootOrdered t i j (neg_lt_neg_iff.mp hij)
    let ζ := OrdinaryInduction.splitDiagonalWeights (R := ℝ)
      (fun i : Fin (n + 1) ↦ if i ∈ F.moving then 1 else 0)
    have hParameter (v : ℝ) (i : Fin (n + 1) ⊕ Fin (n + 1)) :
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt v) i =
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt 0) i + v * ζ i := by
      rcases i with i | i <;>
        dsimp [OrdinaryInduction.splitDiagonalWeights, QuaternionicDeformationParameters.exponentsAt, ζ] <;>
        split_ifs <;> ring
    have hCentralGradingOrder (d : Fin (n + 1) → ℝ)
        (hpos : ∀ i ∈ F.moving, 0 < d i)
        (hsep : ∀ i ∈ F.moving, ∀ j ∉ F.moving, |d j| < d i)
        (p q : Fin (n + 1) ⊕ Fin (n + 1))
        (hpq : OrdinaryInduction.splitDiagonalWeights (R := ℝ) d p <
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) d q) : ζ p ≤ ζ q := by
      rcases p with i | i <;> rcases q with j | j
      all_goals
        simp only [OrdinaryInduction.splitDiagonalWeights, Algebra.algebraMap_self, RingHom.id_apply, Sum.elim_inl, Sum.elim_inr] at hpq
      all_goals
        by_cases hi : i ∈ F.moving <;> by_cases hj : j ∈ F.moving <;>
          simp [ζ, OrdinaryInduction.splitDiagonalWeights, hi, hj]
      all_goals first
        | have h := hsep i hi j hj
          have hu := le_abs_self (d j)
          have hl := neg_le_abs (d j)
          linarith
        | have h := hsep j hj i hi
          have hu := le_abs_self (d i)
          have hl := neg_le_abs (d i)
          linarith
        | have hi' := hpos i hi
          have hj' := hpos j hj
          linarith
    have hMovingAboveFixedGrade (i j : Fin (n + 1)) (hi : i ∈ F.moving) (hj : j ∉ F.moving) :
        quaternionicChamberGrading positiveChamber j < quaternionicChamberGrading positiveChamber i := by
      have hPosition : (positiveChamber.1 j).val < (positiveChamber.1 i).val := by
        by_contra hn
        have hnat : (positiveChamber.1 i).val ≤ (positiveChamber.1 j).val := le_of_not_gt hn
        have h := (hPositiveChamber v₀).2
          (show positiveChamber.1 i ≤ positiveChamber.1 j from hnat)
        rw [hPositiveExponent, hPositiveExponent] at h
        exact (not_le_of_gt (F.moving_above_fixed (v := 0) le_rfl hi hj)) h
      rw [hPositiveGrading, hPositiveGrading]
      exact (add_lt_add_iff_right (1 : ℝ)).mpr (Nat.cast_lt.mpr hPosition)
    have hPositiveGradePositive (i : Fin (n + 1)) : 0 < quaternionicChamberGrading positiveChamber i := by
      rw [hPositiveGrading]
      positivity
    have hPositiveGradeSeparated (i : Fin (n + 1)) (hi : i ∈ F.moving)
        (j : Fin (n + 1)) (hj : j ∉ F.moving) :
        |quaternionicChamberGrading positiveChamber j| < quaternionicChamberGrading positiveChamber i := by
      rw [abs_of_pos (hPositiveGradePositive j)]
      exact hMovingAboveFixedGrade i j hi hj
    let movingPositions : Finset (Fin (n + 1)) := F.moving.image positiveChamber.1
    let positionOrder : Fin movingPositions.card ≃o movingPositions :=
      movingPositions.orderIsoOfFin rfl
    let movingPositionReversal : Equiv.Perm movingPositions :=
      positionOrder.toEquiv.symm.trans (Fin.revPerm.trans positionOrder.toEquiv)
    let reversePositions : Equiv.Perm (Fin (n + 1)) :=
      Equiv.Perm.ofSubtype movingPositionReversal
    have hPositionMember (i : Fin (n + 1)) : positiveChamber.1 i ∈ movingPositions ↔ i ∈ F.moving := by
      constructor
      · intro h
        obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h
        exact positiveChamber.1.injective hji ▸ hj
      · intro hi
        exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    have hReverseMember (k : Fin (n + 1)) : reversePositions k ∈ movingPositions ↔ k ∈ movingPositions :=
      Equiv.Perm.ofSubtype_apply_mem_iff_mem movingPositionReversal k
    have hReverseFixed (k : Fin (n + 1)) (hk : k ∉ movingPositions) : reversePositions k = k :=
      Equiv.Perm.ofSubtype_apply_of_not_mem movingPositionReversal hk
    have hReverseOrder (i j : movingPositions) (hij : i < j) :
        reversePositions j.val < reversePositions i.val := by
      rw [show reversePositions j.val = (movingPositionReversal j).val from
        Equiv.Perm.ofSubtype_apply_coe movingPositionReversal j,
        show reversePositions i.val = (movingPositionReversal i).val from
        Equiv.Perm.ofSubtype_apply_coe movingPositionReversal i]
      change positionOrder (positionOrder.symm j).rev < positionOrder (positionOrder.symm i).rev
      exact positionOrder.strictMono (Fin.rev_lt_rev.mpr (positionOrder.symm.strictMono hij))
    let movingReindex (i : Fin (n + 1)) : Fin (n + 1) := positiveChamber.1.symm (reversePositions (positiveChamber.1 i))
    have hMovingReindexMember (i : Fin (n + 1)) : movingReindex i ∈ F.moving ↔ i ∈ F.moving := by
      rw [← hPositionMember (movingReindex i)]
      simpa only [movingReindex, Equiv.apply_symm_apply] using
        (hReverseMember (positiveChamber.1 i)).trans (hPositionMember i)
    let leviOpposite : QuaternionicOrdinaryChamber (n + 1) :=
      (positiveChamber.1.trans reversePositions, fun k ↦ if k ∈ movingPositions then 1 else -1)
    have hLeviOppositeGrading (i : Fin (n + 1)) : quaternionicChamberGrading leviOpposite i =
        if i ∈ F.moving then quaternionicChamberGrading positiveChamber (movingReindex i)
          else -quaternionicChamberGrading positiveChamber i := by
      have hmem := (hReverseMember (positiveChamber.1 i)).trans (hPositionMember i)
      by_cases hi : i ∈ F.moving
      · have hm := hmem.mpr hi
        simp [leviOpposite, quaternionicChamberGrading, Equiv.trans_apply, hi, hm,
          hPositiveSigns, movingReindex]
      · have hm : reversePositions (positiveChamber.1 i) ∉ movingPositions :=
          fun h ↦ hi (hmem.mp h)
        have hp : positiveChamber.1 i ∉ movingPositions := fun h ↦ hi ((hPositionMember i).mp h)
        simp [leviOpposite, quaternionicChamberGrading, Equiv.trans_apply, hi, hm,
          hReverseFixed _ hp, hp, hPositiveSigns]
    have hLeviMovingReversed (i j : Fin (n + 1)) (hi : i ∈ F.moving) (hj : j ∈ F.moving)
        (hij : quaternionicChamberGrading positiveChamber i < quaternionicChamberGrading positiveChamber j) :
        quaternionicChamberGrading leviOpposite j < quaternionicChamberGrading leviOpposite i := by
      rw [hPositiveGrading, hPositiveGrading] at hij
      have hpos : positiveChamber.1 i < positiveChamber.1 j := by
        have hval : ((positiveChamber.1 i).val : ℝ) < (positiveChamber.1 j).val := by linarith
        exact_mod_cast hval
      have hrev := hReverseOrder ⟨positiveChamber.1 i, (hPositionMember i).mpr hi⟩
        ⟨positiveChamber.1 j, (hPositionMember j).mpr hj⟩ hpos
      rw [hLeviOppositeGrading, hLeviOppositeGrading, if_pos hj, if_pos hi,
        hPositiveGrading, hPositiveGrading]
      dsimp [movingReindex]
      simp only [Equiv.apply_symm_apply]
      exact (add_lt_add_iff_right (1 : ℝ)).mpr (Nat.cast_lt.mpr (Fin.lt_def.mp hrev))
    have hLeviOppositePositive (i : Fin (n + 1)) (hi : i ∈ F.moving) :
        0 < quaternionicChamberGrading leviOpposite i := by
      rw [hLeviOppositeGrading, if_pos hi]
      exact hPositiveGradePositive _
    have hLeviOppositeSeparated (i : Fin (n + 1)) (hi : i ∈ F.moving)
        (j : Fin (n + 1)) (hj : j ∉ F.moving) :
        |quaternionicChamberGrading leviOpposite j| < quaternionicChamberGrading leviOpposite i := by
      rw [hLeviOppositeGrading, hLeviOppositeGrading, if_neg hj, if_pos hi, abs_neg]
      exact hPositiveGradeSeparated _ ((hMovingReindexMember i).mpr hi) j hj
    have hPositiveGradeInjective : Function.Injective (quaternionicChamberGrading positiveChamber) := by
      intro i j hij
      rw [hPositiveGrading, hPositiveGrading] at hij
      have hval : (positiveChamber.1 i).val = (positiveChamber.1 j).val := by
        exact_mod_cast (add_right_cancel hij)
      exact positiveChamber.1.injective (Fin.ext hval)
    have hLeviMovingOrder (i j : Fin (n + 1)) (hi : i ∈ F.moving) (hj : j ∈ F.moving) :
        quaternionicChamberGrading leviOpposite i < quaternionicChamberGrading leviOpposite j ↔
          quaternionicChamberGrading positiveChamber j < quaternionicChamberGrading positiveChamber i := by
      constructor
      · intro hij
        rcases lt_trichotomy (quaternionicChamberGrading positiveChamber j)
          (quaternionicChamberGrading positiveChamber i) with h | h | h
        · exact h
        · have hji := hPositiveGradeInjective h
          subst j
          exact (lt_irrefl _ hij).elim
        · exact (not_lt_of_gt (hLeviMovingReversed i j hi hj h) hij).elim
      · exact hLeviMovingReversed j i hj hi
    have hLeviEqualDirectionOrder (p q : Fin (n + 1) ⊕ Fin (n + 1)) (heq : ζ p = ζ q)
        (hpq : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (quaternionicChamberGrading leviOpposite) p <
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading leviOpposite) q) :
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (quaternionicChamberGrading (quaternionicOppositeChamber (n + 1) positiveChamber)) p <
            OrdinaryInduction.splitDiagonalWeights (R := ℝ)
              (quaternionicChamberGrading (quaternionicOppositeChamber (n + 1) positiveChamber)) q := by
      rcases p with i | i <;> rcases q with j | j
      · by_cases hi : i ∈ F.moving <;> by_cases hj : j ∈ F.moving <;>
          norm_num [ζ, OrdinaryInduction.splitDiagonalWeights, hi, hj] at heq
        · rw [hOppositeGrading]
          change -quaternionicChamberGrading positiveChamber i < -quaternionicChamberGrading positiveChamber j
          exact neg_lt_neg ((hLeviMovingOrder i j hi hj).mp hpq)
        · simpa [OrdinaryInduction.splitDiagonalWeights, hOppositeGrading,
            hLeviOppositeGrading, hi, hj] using hpq
      · by_cases hi : i ∈ F.moving <;> by_cases hj : j ∈ F.moving <;>
          norm_num [ζ, OrdinaryInduction.splitDiagonalWeights, hi, hj] at heq
        simpa [OrdinaryInduction.splitDiagonalWeights, hOppositeGrading,
          hLeviOppositeGrading, hi, hj] using hpq
      · by_cases hi : i ∈ F.moving <;> by_cases hj : j ∈ F.moving <;>
          norm_num [ζ, OrdinaryInduction.splitDiagonalWeights, hi, hj] at heq
        simpa [OrdinaryInduction.splitDiagonalWeights, hOppositeGrading,
          hLeviOppositeGrading, hi, hj] using hpq
      · by_cases hi : i ∈ F.moving <;> by_cases hj : j ∈ F.moving <;>
          norm_num [ζ, OrdinaryInduction.splitDiagonalWeights, hi, hj] at heq
        · have hji : quaternionicChamberGrading leviOpposite j <
              quaternionicChamberGrading leviOpposite i := by
            simpa only [OrdinaryInduction.splitDiagonalWeights, Algebra.algebraMap_self, RingHom.id_apply, Sum.elim_inr, neg_lt_neg_iff] using hpq
          have hij := (hLeviMovingOrder j i hj hi).mp hji
          simpa [OrdinaryInduction.splitDiagonalWeights, hOppositeGrading] using hij
        · simpa [OrdinaryInduction.splitDiagonalWeights, hOppositeGrading,
            hLeviOppositeGrading, hi, hj] using hpq
    have hLeviRemainingActive (p q : Fin (n + 1) ⊕ Fin (n + 1))
        (hpq : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (quaternionicChamberGrading leviOpposite) p <
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading leviOpposite) q)
        (hqp : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (quaternionicChamberGrading (quaternionicOppositeChamber (n + 1) positiveChamber)) q <
            OrdinaryInduction.splitDiagonalWeights (R := ℝ)
              (quaternionicChamberGrading (quaternionicOppositeChamber (n + 1) positiveChamber)) p) :
        ζ p < ζ q := by
      refine lt_of_le_of_ne (hCentralGradingOrder _ hLeviOppositePositive hLeviOppositeSeparated p q hpq) ?_
      intro heq
      exact not_lt_of_gt (hLeviEqualDirectionOrder p q heq hpq) hqp
    have hLeviComplementCentral (p q : Fin (n + 1) ⊕ Fin (n + 1))
        (hpq : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (quaternionicChamberGrading positiveChamber) p <
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading positiveChamber) q)
        (hqp : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (quaternionicChamberGrading leviOpposite) q <
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading leviOpposite) p) :
        ζ p = ζ q :=
      le_antisymm
        (hCentralGradingOrder _ (fun i _ ↦ hPositiveGradePositive i) hPositiveGradeSeparated p q hpq)
        (hCentralGradingOrder _ hLeviOppositePositive hLeviOppositeSeparated q p hqp)
    have hLeviComplementFactorization (t : Ray) :
        KS.operator t.val positiveChamber (quaternionicOppositeChamber (n + 1) positiveChamber)
            (hPositiveForward t _) =
          KS.operator t.val positiveChamber leviOpposite (hPositiveForward t _) ≫
            KS.operator t.val leviOpposite (quaternionicOppositeChamber (n + 1) positiveChamber)
              (hPositiveBackward t _) :=
      KS.cocycle t.val positiveChamber leviOpposite (quaternionicOppositeChamber (n + 1) positiveChamber)
        (hPositiveForward t _) (hPositiveBackward t _) (hPositiveForward t _)
    let A₀ := Fin m ⊕ (Fin (n + 1) ⊕ Fin (n + 1))
    let weights := quaternionicOrdinaryCanonicalSplitWeights (n + 1) m
    let w := quaternionicOrdinaryCanonicalSplitEigenvalues (n + 1) m
    let cAt (v : ℝ) := quaternionicChamberExponents positiveChamber (F.exponentsAt v)
    let coordinate : A₀ → Option (Fin (n + 1))
      | .inl _ => none
      | .inr (.inl i) => some (positiveChamber.1.symm i)
      | .inr (.inr i) => some (positiveChamber.1.symm i)
    have hWeightCoordinate (v : ℝ) (i : A₀) :
        weights (cAt v) i = rayBase v (coordinate i) := by
      rcases i with z | (i | i)
      · rfl
      · simp [weights, quaternionicOrdinaryCanonicalSplitWeights, cAt,
          quaternionicChamberExponents, hPositiveSigns, rayBase, coordinate]
      · simp [weights, quaternionicOrdinaryCanonicalSplitWeights, cAt,
          quaternionicChamberExponents, hPositiveSigns, rayBase, coordinate]
    have hSignedCoordinate (v : ℝ) (i : A₀ ⊕ A₀) :
        w (cAt v) i = OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (rayBase v) (Sum.map coordinate coordinate i) := by
      rcases i with i | i
      · exact hWeightCoordinate v i
      · exact congrArg Neg.neg (hWeightCoordinate v i)
    have hCoarseRayOrder (u : Ray) (i j : A₀ ⊕ A₀) :
        w (cAt u.val) i ≤ w (cAt u.val) j ↔ w (cAt 0) i ≤ w (cAt 0) j := by
      simpa only [hSignedCoordinate] using
        hRaySignedOrder u (Sum.map coordinate coordinate i) (Sum.map coordinate coordinate j)
    have hCoarseRayBlocks (u : Ray) (i j : A₀ ⊕ A₀) :
        w (cAt u.val) i = w (cAt u.val) j ↔ w (cAt 0) i = w (cAt 0) j := by
      constructor
      · intro h
        exact le_antisymm ((hCoarseRayOrder u i j).mp h.le) ((hCoarseRayOrder u j i).mp h.ge)
      · intro h
        exact le_antisymm ((hCoarseRayOrder u i j).mpr h.le) ((hCoarseRayOrder u j i).mpr h.ge)
    let Φ := (quaternionicSymplecticComplexification
      (signaturePlaneSign (Fin (n + 1 + m)) (Fin (n + 1))) (signaturePlaneSign_square _ _)).trans
        (quaternionicOrdinaryCanonicalLieEquiv (n + 1) m)
    let H (d : Fin (n + 1) → ℝ) : g :=
      (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement (n + 1) m d
    have hSplitMatrix (d : Fin (n + 1) → ℝ) :
        (Φ (H d)).val = Matrix.diagonal (fun i ↦ (w d i : ℂ)) := by
      change (quaternionicOrdinaryCanonicalLieEquiv (n + 1) m
        (quaternionicSymplecticComplexificationMap _
          ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement (n + 1) m d))).val = _
      rw [quaternionicSymplecticComplexificationMap_tmul, one_smul]
      exact quaternionicOrdinaryCanonicalLieEquiv_split (n + 1) m d
    have hSplitLie (d : Fin (n + 1) → ℝ) (v : g) (i j : A₀ ⊕ A₀) :
        (Φ ⁅H d, v⁆).val i j =
          ((w d i - w d j : ℝ) : ℂ) * (Φ v).val i j := by
      rw [Φ.map_lie]
      change ((Φ (H d)).val * (Φ v).val -
        (Φ v).val * (Φ (H d)).val) i j = _
      rw [hSplitMatrix, Matrix.sub_apply, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Complex.ofReal_sub]
      ring
    have hEigenEntry (d : Fin (n + 1) → ℝ) (v : g) (r : ℝ)
        (hv : ⁅H d, v⁆ = (r : ℂ) • v) (i j : A₀ ⊕ A₀)
        (hne : w d i - w d j ≠ r) : (Φ v).val i j = 0 :=
      splitAdjointEigenvector_entry_eq_zero Φ (H d) (weights d) (hSplitLie d) v r hv i j hne
    have hParabolicCoordinates (d : Fin (n + 1) → ℝ) (v : g) :
        v ∈ quaternionicResidualOrdinaryParabolic (n + 1) m d ↔
          Φ v ∈ SectionFour.lemma47SplitParabolicMatrixLie (weights d) :=
      nonnegativeAdjoint_mem_iff_splitParabolicMatrix Φ (H d) (weights d) (hSplitLie d) v
    have hLeviTransfer (d e : Fin (n + 1) → ℝ)
        (hblock : ∀ i j : A₀ ⊕ A₀, w d i = w d j → w e i = w e j) :
        quaternionicResidualOrdinaryLevi (n + 1) m d ≤ quaternionicResidualOrdinaryLevi (n + 1) m e := by
      intro v hv
      have hcomm := quaternionicResidualOrdinaryLeviCanonicalEquiv_commutes (n + 1) m d ⟨v, hv⟩
      have he : Commute (Φ v).val (Matrix.diagonal (fun i ↦ (w e i : ℂ))) := by
        apply (SectionFour.commute_realDiagonal_iff_support (w e) (Φ v).val).mpr
        intro i j hij
        exact (SectionFour.commute_realDiagonal_iff_support (w d) (Φ v).val).mp
          hcomm i j (fun h ↦ hij (hblock i j h))
      change ⁅H e, v⁆ = 0
      apply Φ.injective
      refine (Φ.map_lie (H e) v).trans (Eq.trans ?_ (map_zero Φ).symm)
      apply Subtype.ext
      change (Φ (H e)).val * (Φ v).val - (Φ v).val * (Φ (H e)).val = 0
      rw [hSplitMatrix]
      exact sub_eq_zero.mpr he.eq.symm
    have hCoarseLeviEqual (u : Ray) :
        quaternionicResidualOrdinaryLevi (n + 1) m (cAt u.val) =
          quaternionicResidualOrdinaryLevi (n + 1) m (cAt 0) :=
      le_antisymm
        (hLeviTransfer _ _ (fun i j h ↦ (hCoarseRayBlocks u i j).mp h))
        (hLeviTransfer _ _ (fun i j h ↦ (hCoarseRayBlocks u i j).mpr h))
    have hRadicalSupport (d : Fin (n + 1) → ℝ) (v : g)
        (hv : v ∈ quaternionicResidualOrdinaryRadical (n + 1) m d)
        (i j : A₀ ⊕ A₀) (hij : w d i ≤ w d j) : (Φ v).val i j = 0 := by
      let entry : Module.Dual ℂ g :=
        (Matrix.entryLinearMap ℂ ℂ i j).comp
          ((LieAlgebra.Symplectic.sp A₀ ℂ).incl.toLinearMap.comp Φ.toLinearMap)
      have hle : (quaternionicResidualOrdinaryRadical (n + 1) m d).toSubmodule ≤ entry.ker := by
        rw [quaternionicResidualOrdinaryRadical_eigenspaces]
        refine iSup_le fun r ↦ iSup_le fun hr v hv ↦ ?_
        exact hEigenEntry d v r (Module.End.mem_eigenspace_iff.mp hv) i j (by linarith)
      exact hle hv
    have hProjectionDifference (d : Fin (n + 1) → ℝ)
        (v : quaternionicResidualOrdinaryParabolic (n + 1) m d) :
        v.val - (quaternionicResidualOrdinaryLeviProjection (n + 1) m d v).val ∈
          quaternionicResidualOrdinaryRadical (n + 1) m d := by
      obtain ⟨z, u, hv⟩ := quaternionicResidualOrdinary_exists_split (n + 1) m d v
      let zq : quaternionicResidualOrdinaryParabolic (n + 1) m d :=
        ⟨z.val, adjointCentralizer_le_nonnegative (H d) z.property⟩
      let uq : quaternionicResidualOrdinaryParabolic (n + 1) m d :=
        ⟨u.val, quaternionicResidualOrdinaryRadical_le_parabolic (n + 1) m d u.property⟩
      have he : v = zq + uq := Subtype.ext hv
      have hp : quaternionicResidualOrdinaryLeviProjection (n + 1) m d v = z := by
        rw [he, map_add, quaternionicResidualOrdinaryLeviProjection_left,
          (quaternionicResidualOrdinaryLeviProjection_kernel (n + 1) m d uq).mpr u.property, add_zero]
      rw [hp, hv, add_sub_cancel_left]
      exact u.property
    have hProjectionEntry (d : Fin (n + 1) → ℝ)
        (v : quaternionicResidualOrdinaryParabolic (n + 1) m d) (i j : A₀ ⊕ A₀) :
        (Φ (quaternionicResidualOrdinaryLeviProjection (n + 1) m d v).val).val i j =
          if w d i = w d j then (Φ v.val).val i j else 0 := by
      by_cases hij : w d i = w d j
      · rw [if_pos hij]
        have hz := hRadicalSupport d _ (hProjectionDifference d v) i j (le_of_eq hij)
        change (Φ (v.val - (quaternionicResidualOrdinaryLeviProjection (n + 1) m d v).val)).val i j = 0 at hz
        rw [map_sub] at hz
        exact (sub_eq_zero.mp hz).symm
      · rw [if_neg hij]
        exact (SectionFour.commute_realDiagonal_iff_support (w d) _).mp
          (quaternionicResidualOrdinaryLeviCanonicalEquiv_commutes (n + 1) m d
            (quaternionicResidualOrdinaryLeviProjection (n + 1) m d v)) i j hij
    let Idx := (Fin (n + 1 + m) ⊕ Fin (n + 1)) ⊕ (Fin (n + 1 + m) ⊕ Fin (n + 1))
    let matrixCoordinates : Matrix Idx Idx ℂ ≃ₐ[ℂ] Matrix (A₀ ⊕ A₀) (A₀ ⊕ A₀) ℂ :=
      quaternionicOrdinaryCanonicalMatrixEquiv (n + 1) m
    have hMatrixSplit (d : Fin (n + 1) → ℝ) :
        matrixCoordinates (quaternionicResidualSplitElement (n + 1) m d).val.val =
          Matrix.diagonal (fun i ↦ (w d i : ℂ)) := by
      exact (quaternionicOrdinaryCanonicalMatrixEquiv_lie (n + 1) m
        (quaternionicResidualSplitElement (n + 1) m d).val).trans
          (quaternionicOrdinaryCanonicalLieEquiv_split (n + 1) m d)
    have hDiagonalEvaluation (d : A₀ ⊕ A₀ → ℂ) (p : Polynomial ℂ) :
        Polynomial.aeval (Matrix.diagonal d) p = Matrix.diagonal (fun i ↦ p.eval (d i)) := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, hp, hq, Polynomial.eval_add, Matrix.diagonal_add]
      | monomial n r =>
        rw [Polynomial.aeval_monomial, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_pow]
        ext i j
        by_cases hij : i = j <;>
          simp [Matrix.diagonal_mul, Polynomial.eval_monomial, hij]
    have hMatrixPolynomial (d e : Fin (n + 1) → ℝ)
        (hblock : ∀ i j : A₀ ⊕ A₀, w d i = w d j → w e i = w e j) :
        ∃ p : Polynomial ℂ,
          Polynomial.aeval (quaternionicResidualSplitElement (n + 1) m d).val.val p =
            (quaternionicResidualSplitElement (n + 1) m e).val.val := by
      let nodes : Finset ℂ := Finset.univ.image (fun i : A₀ ⊕ A₀ ↦ (w d i : ℂ))
      have hNode (i : A₀ ⊕ A₀) : (w d i : ℂ) ∈ nodes :=
        Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      let representative (z : ℂ) (hz : z ∈ nodes) : A₀ ⊕ A₀ :=
        Classical.choose (Finset.mem_image.mp hz)
      have hRepresentative (z : ℂ) (hz : z ∈ nodes) :
          (w d (representative z hz) : ℂ) = z :=
        (Classical.choose_spec (Finset.mem_image.mp hz)).2
      let values (z : ℂ) : ℂ := if hz : z ∈ nodes then (w e (representative z hz) : ℂ) else 0
      have hValue (i : A₀ ⊕ A₀) : values (w d i : ℂ) = (w e i : ℂ) := by
        rw [show values (w d i : ℂ) = (w e (representative (w d i : ℂ) (hNode i)) : ℂ) from
          dif_pos (hNode i)]
        exact congrArg Complex.ofReal (hblock _ i
          (Complex.ofReal_injective (hRepresentative (w d i : ℂ) (hNode i))))
      let p := Lagrange.interpolate nodes (fun z : ℂ ↦ z) values
      have hEvaluation (i : A₀ ⊕ A₀) : p.eval (w d i : ℂ) = (w e i : ℂ) := by
        change (Lagrange.interpolate nodes (fun z : ℂ ↦ z) values).eval (w d i : ℂ) = _
        rw [Lagrange.eval_interpolate_at_node values (fun _ _ _ _ h ↦ h) (hNode i)]
        exact hValue i
      refine ⟨p, matrixCoordinates.injective ?_⟩
      have hMap := DFunLike.congr_fun
        (Polynomial.aeval_algHom matrixCoordinates.toAlgHom
          (quaternionicResidualSplitElement (n + 1) m d).val.val) p
      calc
        matrixCoordinates (Polynomial.aeval (quaternionicResidualSplitElement (n + 1) m d).val.val p) =
            Polynomial.aeval (matrixCoordinates (quaternionicResidualSplitElement (n + 1) m d).val.val) p := hMap.symm
        _ = matrixCoordinates (quaternionicResidualSplitElement (n + 1) m e).val.val := by
          rw [hMatrixSplit, hDiagonalEvaluation, hMatrixSplit]
          exact congrArg Matrix.diagonal (funext hEvaluation)
    have hPolynomialCentralizer {I B : Type} [Fintype I] [DecidableEq I]
        [CommRing B] [Algebra ℂ B] (M : Matrix I I B) (D E : Matrix I I ℂ)
        (p : Polynomial ℂ) (hp : Polynomial.aeval D p = E) :
        matrixCentralizerIdeal M E ≤ matrixCentralizerIdeal M D := by
      let J := matrixCentralizerIdeal M D
      let R := B ⧸ J
      let q : B →ₐ[ℂ] R := Ideal.Quotient.mkₐ ℂ J
      have hKer : J ≤ RingHom.ker q.toRingHom := fun _ hz ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hz
      have hComm := (matrixCentralizerIdeal_le_ker_iff M D q).mp hKer
      have hEval := DFunLike.congr_fun (Polynomial.aeval_algHom (Algebra.ofId ℂ R).mapMatrix D) p
      change Polynomial.aeval (D.map (algebraMap ℂ R)) p =
        (Polynomial.aeval D p).map (algebraMap ℂ R) at hEval
      have hImage := hEval.trans (congrArg (fun X : Matrix I I ℂ ↦ X.map (algebraMap ℂ R)) hp)
      have hPolynomial (g : Polynomial ℂ) :
          Commute (M.map q.toRingHom) (Polynomial.aeval (D.map (algebraMap ℂ R)) g) := by
        induction g using Polynomial.induction_on' with
        | add g k hg hk => simpa only [map_add] using hg.add_right hk
        | monomial n r =>
          rw [Polynomial.aeval_monomial]
          exact (Algebra.commute_algebraMap_right r _).mul_right (hComm.pow_right n)
      have he : Commute (M.map q.toRingHom) (E.map (algebraMap ℂ R)) :=
        hImage ▸ hPolynomial p
      have heKer := (matrixCentralizerIdeal_le_ker_iff M E q).mpr he
      exact fun _ hz ↦ Ideal.Quotient.eq_zero_iff_mem.mp (heKer hz)
    have hOriginalSplit (d : Fin (n + 1) → ℝ) :
        (quaternionicSymplecticComplexification
          (signaturePlaneSign (Fin (n + 1 + m)) (Fin (n + 1))) (signaturePlaneSign_square _ _) (H d)).val =
          (quaternionicResidualSplitElement (n + 1) m d).val.val := by
      change (quaternionicSymplecticComplexificationMap _
        ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement (n + 1) m d)).val = _
      rw [quaternionicSymplecticComplexificationMap_tmul, one_smul]
    have hCentralizerIdealLe (d e : Fin (n + 1) → ℝ)
        (hblock : ∀ i j : A₀ ⊕ A₀, w d i = w d j → w e i = w e j) :
        quaternionicLieCentralizerHopfIdeal (n + 1 + m) (n + 1) (H e) ≤
          quaternionicLieCentralizerHopfIdeal (n + 1 + m) (n + 1) (H d) := by
      apply TauCeti.HopfIdeal.toIdeal_le_toIdeal.mp
      rw [quaternionicLieCentralizerHopfIdeal_toIdeal,
        quaternionicLieCentralizerHopfIdeal_toIdeal, hOriginalSplit, hOriginalSplit]
      exact (hMatrixPolynomial d e hblock).elim fun p hp ↦
        hPolynomialCentralizer (quaternionicCompactProductMatrix (n + 1 + m) (n + 1)) _ _ p hp
    have hCoarseCompactIdealEqual (u : Ray) :
        quaternionicLieCentralizerHopfIdeal (n + 1 + m) (n + 1) (H (cAt u.val)) =
          quaternionicLieCentralizerHopfIdeal (n + 1 + m) (n + 1) (H (cAt 0)) :=
      le_antisymm
        (hCentralizerIdealLe _ _ (fun i j h ↦ (hCoarseRayBlocks u i j).mpr h))
        (hCentralizerIdealLe _ _ (fun i j h ↦ (hCoarseRayBlocks u i j).mp h))
    have hCoarseCompactComparison (u : Ray) :
        ∃ e : quaternionicLieCentralizerCoordinateAlgebra (n + 1 + m) (n + 1) (H (cAt u.val)) ≅
            quaternionicLieCentralizerCoordinateAlgebra (n + 1 + m) (n + 1) (H (cAt 0)),
          quaternionicLieCentralizerRestriction (n + 1 + m) (n + 1) (H (cAt u.val)) ≫ e.hom =
            quaternionicLieCentralizerRestriction (n + 1 + m) (n + 1) (H (cAt 0)) := by
      let A := CommHopfAlgCat.of ℂ
        (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1))
      let h := hCoarseCompactIdealEqual u
      let e : quaternionicLieCentralizerCoordinateAlgebra (n + 1 + m) (n + 1) (H (cAt u.val)) ≅
          quaternionicLieCentralizerCoordinateAlgebra (n + 1 + m) (n + 1) (H (cAt 0)) :=
        { hom := CommHopfAlgCat.quotientMapOfLe A h.le
          inv := CommHopfAlgCat.quotientMapOfLe A h.ge
          hom_inv_id := (CommHopfAlgCat.quotientMapOfLe_comp A h.le h.ge).trans
            (CommHopfAlgCat.quotientMapOfLe_refl A _)
          inv_hom_id := (CommHopfAlgCat.quotientMapOfLe_comp A h.ge h.le).trans
            (CommHopfAlgCat.quotientMapOfLe_refl A _) }
      exact ⟨e, CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe A h.le⟩
    choose coarseCompactIso hCoarseCompactSquare using hCoarseCompactComparison
    let globalCoordinates := ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1)
    let coarseCoordinates (v : ℝ) := quaternionicResidualOrdinaryCompactCoordinates (n + 1) m (cAt v)
    letI coarseRing (v : ℝ) : CommRing (coarseCoordinates v) := inferInstance
    letI coarseAlgebra (v : ℝ) : Algebra ℂ (coarseCoordinates v) := inferInstance
    letI coarseModule (v : ℝ) : Module ℂ (coarseCoordinates v) := Algebra.toModule
    letI coarseHopf (v : ℝ) : HopfAlgebra ℂ (coarseCoordinates v) := inferInstance
    let coarseLevi (v : ℝ) := quaternionicResidualOrdinaryLevi (n + 1) m (cAt v)
    let coarsePair (v : ℝ) := quaternionicResidualOrdinaryLeviPair (n + 1) m (cAt v)
    let coarseAmbient (v : ℝ) := quaternionicLieCentralizerAmbientPair (n + 1 + m) (n + 1) (H (cAt v))
    let coarseCoordinateMap (u : Ray) :=
      (coarseCompactIso u).hom.hom
    let coarseLeviEquiv (u : Ray) : coarseLevi u.val ≃ₗ⁅ℂ⁆ coarseLevi 0 :=
      LieEquiv.ofEq (coarseLevi u.val) (coarseLevi 0)
        (congrArg (fun L : LieSubalgebra ℂ g ↦ (L : Set g)) (hCoarseLeviEqual u))
    have hLeviInclusions {G : Type} [LieRing G] [LieAlgebra ℂ G]
        (L M : LieSubalgebra ℂ G) (h : L = M) :
        let e := LieEquiv.ofEq L M (congrArg (fun V : LieSubalgebra ℂ G ↦ (V : Set G)) h)
        M.incl.toLinearMap.comp e.toLinearMap = L.incl.toLinearMap ∧
          L.incl.toLinearMap.comp e.symm.toLinearMap = M.incl.toLinearMap ∧
          ∀ x : L, (e x).val = x.val := ⟨rfl, rfl, fun _ ↦ rfl⟩
    have hCoarseLeviIncl (u : Ray) :=
      hLeviInclusions (coarseLevi u.val) (coarseLevi 0) (hCoarseLeviEqual u)
    have hCoarseCoordinateSquare (u : Ray) :
        (coarseCoordinateMap u).comp
            (quaternionicLieCentralizerRestriction (n + 1 + m) (n + 1) (H (cAt u.val))).hom =
          (quaternionicLieCentralizerRestriction (n + 1 + m) (n + 1) (H (cAt 0))).hom := by
      ext z
      exact congrArg (fun f : CommHopfAlgCat.of ℂ
        (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1)) ⟶
          quaternionicLieCentralizerCoordinateAlgebra (n + 1 + m) (n + 1) (H (cAt 0)) ↦ f.hom z)
        (hCoarseCompactSquare u)
    have hCorestrictComp {B C D V : Type} [CommRing B] [HopfAlgebra ℂ B]
        [CommRing C] [HopfAlgebra ℂ C] [CommRing D] [HopfAlgebra ℂ D]
        [AddCommGroup V] [Module ℂ V] (φ : B →ₐc[ℂ] C) (ψ : C →ₐc[ℂ] D)
        (χ : B →ₐc[ℂ] D) (he : ψ.comp φ = χ) (c : TauCeti.Comodule ℂ B V) :
        corestrictRationalComodule ψ.toCoalgHom (corestrictRationalComodule φ.toCoalgHom c) =
          corestrictRationalComodule χ.toCoalgHom c :=
      (corestrictRationalComodule_comp φ ψ c).trans
        (congrArg (fun k : B →ₐc[ℂ] D ↦ corestrictRationalComodule k.toCoalgHom c) he)
    have hCoarseAmbientCorestrict (u : Ray) :=
      hCorestrictComp
        (quaternionicLieCentralizerRestriction (n + 1 + m) (n + 1) (H (cAt u.val))).hom
        (coarseCoordinateMap u) (quaternionicLieCentralizerRestriction (n + 1 + m) (n + 1) (H (cAt 0))).hom
        (hCoarseCoordinateSquare u) (originalQuaternionicSymplecticCartanPair (n + 1 + m) (n + 1)).adjoint
    have hTangentComp {B C D : Type} [CommRing B] [HopfAlgebra ℂ B]
        [CommRing C] [HopfAlgebra ℂ C] [CommRing D] [HopfAlgebra ℂ D]
        (φ : B →ₐc[ℂ] C) (ψ : C →ₐc[ℂ] D) (χ : B →ₐc[ℂ] D)
        (he : ψ.comp φ = χ) (z : AlgebraicGroupLieAlgebra ℂ D) :
        coordinateTangentMap φ (coordinateTangentMap ψ z) = coordinateTangentMap χ z :=
      DFunLike.congr_fun ((coordinateTangentMap_comp φ ψ).symm.trans
        (congrArg (fun k : B →ₐc[ℂ] D ↦ coordinateTangentMap k) he)) z
    have hCoarsePairTangent (u : Ray) (D : AlgebraicGroupLieAlgebra ℂ (coarseCoordinates 0)) :
        coarseLeviEquiv u ((coarsePair u.val).inclusion (coordinateTangentMap (coarseCoordinateMap u) D)) =
          (coarsePair 0).inclusion D := by
      apply Subtype.ext
      exact congrArg (originalQuaternionicSymplecticCartanPair (n + 1 + m) (n + 1)).inclusion
        (hTangentComp _ _ _ (hCoarseCoordinateSquare u) D)
    have hRestrictAdjoint {B C V W : Type} [CommRing B] [HopfAlgebra ℂ B]
        [CommRing C] [HopfAlgebra ℂ C] [AddCommGroup V] [Module ℂ V]
        [AddCommGroup W] [Module ℂ W] (φ : B →ₐc[ℂ] C)
        (c : TauCeti.Comodule ℂ B V) (d : TauCeti.Comodule ℂ B W)
        (j : V →ₗ[ℂ] W) (hj : (j.rTensor B).comp c.coact = d.coact.comp j) :
        (j.rTensor C).comp (corestrictRationalComodule φ.toCoalgHom c).coact =
          (corestrictRationalComodule φ.toCoalgHom d).coact.comp j := by
      letI := c
      letI := d
      let F : TauCeti.Comodule.Hom ℂ B V W := ⟨j, hj⟩
      letI := corestrictRationalComodule φ.toCoalgHom c
      letI := corestrictRationalComodule φ.toCoalgHom d
      exact (TauCeti.Comodule.corestrictHom φ.toCoalgHom F).map_coact
    have hCoarseRestrictedAdjoint (u : Ray) :
        ((coarseLevi u.val).incl.toLinearMap.rTensor (coarseCoordinates 0)).comp
            (corestrictRationalComodule (coarseCoordinateMap u).toCoalgHom (coarsePair u.val).adjoint).coact =
          (coarseAmbient 0).adjoint.coact.comp (coarseLevi u.val).incl.toLinearMap := by
      have hj := hRestrictAdjoint (coarseCoordinateMap u) (coarsePair u.val).adjoint
        (coarseAmbient u.val).adjoint (coarseLevi u.val).incl.toLinearMap
        (quaternionicResidualOrdinaryLeviPair_adjoint (n + 1) m (cAt u.val))
      exact hj.trans (congrArg (fun c : TauCeti.Comodule ℂ (coarseCoordinates 0) g ↦
        c.coact.comp (coarseLevi u.val).incl.toLinearMap) (hCoarseAmbientCorestrict u))
    have hCoarsePairAdjoint (u : Ray) :
        ((coarseLeviEquiv u).toLinearMap.rTensor (coarseCoordinates 0)).comp
            (corestrictRationalComodule (coarseCoordinateMap u).toCoalgHom (coarsePair u.val).adjoint).coact =
          (coarsePair 0).adjoint.coact.comp (coarseLeviEquiv u).toLinearMap := by
      letI : Module.Flat ℂ (coarseCoordinates 0) :=
        @Module.Flat.of_free ℂ (coarseCoordinates 0) _ _ _
          (Module.Free.of_divisionRing ℂ (coarseCoordinates 0))
      exact rTensor_colinear_of_injective_factor
        (coarseLevi 0).incl.toLinearMap Subtype.val_injective
        (coarseLeviEquiv u).toLinearMap (coarseLevi u.val).incl.toLinearMap
        (corestrictRationalComodule (coarseCoordinateMap u).toCoalgHom (coarsePair u.val).adjoint).coact
        (coarsePair 0).adjoint.coact (coarseAmbient 0).adjoint.coact
        (hCoarseLeviIncl u).1 (quaternionicResidualOrdinaryLeviPair_adjoint (n + 1) m (cAt 0))
        (hCoarseRestrictedAdjoint u)
    have hCoarseInverseTangent (u : Ray) :
        (coarseLeviEquiv u).symm.toLieHom.comp (coarsePair 0).inclusion =
          (SectionFour.coordinateRestrictedPair (coarsePair u.val) (coarseCoordinateMap u)).inclusion := by
      apply LieHom.ext
      intro D
      apply (coarseLeviEquiv u).injective
      exact ((coarseLeviEquiv u).apply_symm_apply ((coarsePair 0).inclusion D)).trans
        (hCoarsePairTangent u D).symm
    have hCoarseInverseAdjoint (u : Ray) :
        ((coarseLeviEquiv u).symm.toLinearMap.rTensor (coarseCoordinates 0)).comp
            (coarsePair 0).adjoint.coact =
          (SectionFour.coordinateRestrictedPair (coarsePair u.val) (coarseCoordinateMap u)).adjoint.coact.comp
            (coarseLeviEquiv u).symm.toLinearMap := by
      letI : Module.Flat ℂ (coarseCoordinates 0) :=
        @Module.Flat.of_free ℂ (coarseCoordinates 0) _ _ _
          (Module.Free.of_divisionRing ℂ (coarseCoordinates 0))
      exact rTensor_colinear_of_injective_factor
        (coarseLevi u.val).incl.toLinearMap Subtype.val_injective
        (coarseLeviEquiv u).symm.toLinearMap (coarseLevi 0).incl.toLinearMap
        (coarsePair 0).adjoint.coact
        (corestrictRationalComodule (coarseCoordinateMap u).toCoalgHom (coarsePair u.val).adjoint).coact
        (coarseAmbient 0).adjoint.coact (hCoarseLeviIncl u).2.1 (hCoarseRestrictedAdjoint u)
        (quaternionicResidualOrdinaryLeviPair_adjoint (n + 1) m (cAt 0))
    let coarseModuleTransport (u : Ray) : GKModule.{0} (coarsePair u.val) ⥤ GKModule.{0} (coarsePair 0) :=
      GKModule.restrictCompactFunctor
          (SectionFour.coordinatePairRestriction (coarsePair u.val) (coarseCoordinateMap u)) ⋙
        GKModule.restrictLieFunctor (coarseLeviEquiv u).symm.toLieHom
          (hCoarseInverseTangent u) (hCoarseInverseAdjoint u)
    let coarseCoordinateInverse (u : Ray) :=
      (coarseCompactIso u).inv.hom
    have hCoarseCoordinateInverseComp (u : Ray) :
        (coarseCoordinateInverse u).comp (coarseCoordinateMap u) = BialgHom.id ℂ (coarseCoordinates u.val) := by
      ext z
      exact congrArg (fun f : quaternionicLieCentralizerCoordinateAlgebra (n + 1 + m) (n + 1) (H (cAt u.val)) ⟶
        quaternionicLieCentralizerCoordinateAlgebra (n + 1 + m) (n + 1) (H (cAt u.val)) ↦ f.hom z)
        (coarseCompactIso u).hom_inv_id
    have hCoarseCoordinateCompInverse (u : Ray) :
        (coarseCoordinateMap u).comp (coarseCoordinateInverse u) = BialgHom.id ℂ (coarseCoordinates 0) := by
      ext z
      exact congrArg (fun f : quaternionicLieCentralizerCoordinateAlgebra (n + 1 + m) (n + 1) (H (cAt 0)) ⟶
        quaternionicLieCentralizerCoordinateAlgebra (n + 1 + m) (n + 1) (H (cAt 0)) ↦ f.hom z)
        (coarseCompactIso u).inv_hom_id
    have hCorestrictOfInverse {B C V : Type} [CommRing B] [HopfAlgebra ℂ B]
        [CommRing C] [HopfAlgebra ℂ C] [AddCommGroup V] [Module ℂ V]
        (φ : B →ₐc[ℂ] C) (ψ : C →ₐc[ℂ] B) (h : ψ.comp φ = BialgHom.id ℂ B)
        (c : TauCeti.Comodule ℂ B V) :
        corestrictRationalComodule ψ.toCoalgHom (corestrictRationalComodule φ.toCoalgHom c) = c := by
      rw [corestrictRationalComodule_comp, h]
      apply TauCeti.Comodule.ext
      change (TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V) (LinearMap.id : B →ₗ[ℂ] B)).comp c.coact = c.coact
      simp only [TensorProduct.map_id, LinearMap.id_comp]
    have hCoarseReverseTangent (u : Ray) :
        (coarseLeviEquiv u).toLieHom.comp (coarsePair u.val).inclusion =
          (SectionFour.coordinateRestrictedPair (coarsePair 0) (coarseCoordinateInverse u)).inclusion := by
      apply LieHom.ext
      intro D
      have ht : coordinateTangentMap (coarseCoordinateMap u)
          (coordinateTangentMap (coarseCoordinateInverse u) D) = D := by
        exact (hTangentComp _ _ _ (hCoarseCoordinateInverseComp u) D).trans
          (DFunLike.congr_fun coordinateTangentMap_id D)
      exact (congrArg (fun z ↦ coarseLeviEquiv u ((coarsePair u.val).inclusion z)) ht.symm).trans
        (hCoarsePairTangent u (coordinateTangentMap (coarseCoordinateInverse u) D))
    have hCoarseReverseAdjoint (u : Ray) :
        ((coarseLeviEquiv u).toLinearMap.rTensor (coarseCoordinates u.val)).comp
            (coarsePair u.val).adjoint.coact =
          (SectionFour.coordinateRestrictedPair (coarsePair 0) (coarseCoordinateInverse u)).adjoint.coact.comp
            (coarseLeviEquiv u).toLinearMap := by
      have hj := hRestrictAdjoint (coarseCoordinateInverse u)
        (corestrictRationalComodule (coarseCoordinateMap u).toCoalgHom (coarsePair u.val).adjoint)
        (coarsePair 0).adjoint (coarseLeviEquiv u).toLinearMap (hCoarsePairAdjoint u)
      have he := hCorestrictOfInverse (coarseCoordinateMap u) (coarseCoordinateInverse u)
        (hCoarseCoordinateInverseComp u) (coarsePair u.val).adjoint
      exact (congrArg (fun c : TauCeti.Comodule ℂ (coarseCoordinates u.val) (coarseLevi u.val) ↦
        ((coarseLeviEquiv u).toLinearMap.rTensor (coarseCoordinates u.val)).comp c.coact) he.symm).trans hj
    let coarseModuleInverse (u : Ray) : GKModule.{0} (coarsePair 0) ⥤ GKModule.{0} (coarsePair u.val) :=
      GKModule.restrictCompactFunctor
          (SectionFour.coordinatePairRestriction (coarsePair 0) (coarseCoordinateInverse u)) ⋙
        GKModule.restrictLieFunctor (coarseLeviEquiv u).toLieHom
          (hCoarseReverseTangent u) (hCoarseReverseAdjoint u)
    let hCoarseRoundtrip (u : Ray) :=
      inverseCoordinateRestrictionIso (coarsePair u.val) (coarsePair 0)
        (coarseCoordinateMap u) (coarseCoordinateInverse u)
        (coarseLeviEquiv u).symm.toLieHom (coarseLeviEquiv u).toLieHom
        (hCoarseInverseTangent u) (hCoarseInverseAdjoint u)
        (hCoarseReverseTangent u) (hCoarseReverseAdjoint u)
        (hCoarseCoordinateInverseComp u) (coarseLeviEquiv u).symm_apply_apply
    have hPositiveStages (t : Ray) :=
      quaternionicChamber_positive_induction_in_stages n m lam F.exponentsAt t.val
        positiveChamber (hPositiveChamber t) hSplitMatrix hParabolicCoordinates
        hLeviTransfer hProjectionEntry hCentralizerIdealLe
        (@hCorestrictComp) (@hTangentComp) (@hRestrictAdjoint)
    have hPositiveSummands (t : Ray) :=
      quaternionicChamber_positive_summands (n + 1) m lam F.exponentsAt t.val positiveChamber KS
        hKSpositive (hPositiveChamber t)
        (hPositiveForward t (quaternionicOppositeChamber (n + 1) positiveChamber)) (hPositiveStages t)
    choose rayStage rayCharacter hRayCharacterValue rayStages hRayStagesEvaluation
      hRayRelativeSpan hRayPositive using hPositiveSummands
    let rayZeroInduction (u : Ray) : GKModule.{0} (coarsePair u.val) :=
      quaternionicCoarseZeroInduction (n + 1) m (cAt u.val) (rayStage u)
        (quaternionicChamberDegrees positiveChamber lam)
    let rayCoefficient := quaternionicResidualOrdinaryNormalizedCoefficient (n + 1) m
      (quaternionicChamberDegrees positiveChamber lam) 0
    let rayEvaluation (u : Ray) : (rayZeroInduction u).V →ₗ[ℂ] rayCoefficient.V :=
      (rayStage u).inner.parameterEvaluation (rayStage u).coarse_bracket
        (rayStage u).zeroCharacter rayCoefficient
    let rayZeroTransport (u : Ray) :=
      quaternionicCoarseZeroTransport (n + 1) m (cAt u.val) (cAt 0) (rayStage u) (rayStage v₀)
        (coarseCoordinateMap u) (coarseCoordinateInverse u) (coarseLeviEquiv u)
        (hCoarseInverseTangent u) (hCoarseInverseAdjoint u)
        (hCoarseReverseTangent u) (hCoarseReverseAdjoint u)
        (hCoarseCoordinateInverseComp u) (hCoarseCoordinateCompInverse u)
        (hCoarseLeviIncl u).2.2 (hCoarseCoordinateSquare u)
        (quaternionicChamberDegrees positiveChamber lam)
    let rayZeroIso (u : Ray) := (rayZeroTransport u).iso
    let rayZeroLinear (u : Ray) :=
      coordinateTransportLinear (coarsePair u.val) (coarsePair 0)
        (coarseCoordinateMap u) (coarseLeviEquiv u).symm.toLieHom
        (hCoarseInverseTangent u) (hCoarseInverseAdjoint u)
        (rayZeroInduction u) (rayZeroInduction v₀) (rayZeroIso u)
    let rayToFixedZero (u : Ray) :
        rayZeroInduction u ≅ (coarseModuleInverse u).obj (rayZeroInduction v₀) :=
      (hCoarseRoundtrip u (rayZeroInduction u)).symm ≪≫
        (coarseModuleInverse u).mapIso (rayZeroIso u)
    have hCoarseInverseIrreducible (u : Ray) (X : GKModule.{0} (coarsePair 0))
        (hX : X.IsIrreducible) : ((coarseModuleInverse u).obj X).IsIrreducible := by
      exact coordinateRestriction_irreducible (coarsePair 0) (coarsePair u.val)
        (coarseCoordinateInverse u) (coarseLeviEquiv u).toLieHom
        (hCoarseReverseTangent u) (hCoarseReverseAdjoint u)
        (Function.LeftInverse.injective
          (show Function.LeftInverse (coarseCoordinateMap u) (coarseCoordinateInverse u) from
            fun z ↦ DFunLike.congr_fun (hCoarseCoordinateCompInverse u) z))
        (coarseLeviEquiv u).surjective X hX
    have hFixedTempered := (hKSpositive 0 positiveChamber
      (hPositiveChamber v₀).1 (hPositiveChamber v₀).2 (rayStage v₀)).1
    refine Exists.elim hFixedTempered fun temperedSize hTypes ↦ ?_
    refine Exists.elim hTypes fun temperedTypes hSum ↦ ?_
    refine Exists.elim hSum fun temperedBicone hDecomposition ↦ ?_
    let hTemperedBilimit := Classical.choice hDecomposition.1
    have hTemperedIrreducible := hDecomposition.2.1
    let temperedIso := Classical.choice hDecomposition.2.2
    let rayTempered (u : Ray) (i : Fin temperedSize) := (coarseModuleInverse u).obj (temperedTypes i)
    letI coarseInverseAdditive (u : Ray) : (coarseModuleInverse u).Additive := by
      dsimp only [coarseModuleInverse]
      infer_instance
    let rayTemperedBicone (u : Ray) := (coarseModuleInverse u).mapBicone temperedBicone
    have hRayTemperedBilimit (u : Ray) : (rayTemperedBicone u).IsBilimit :=
      isBilimitOfPreserves (coarseModuleInverse u) hTemperedBilimit
    have hRayTemperedIrreducible (u : Ray) (i : Fin temperedSize) : (rayTempered u i).IsIrreducible :=
      hCoarseInverseIrreducible u (temperedTypes i) (hTemperedIrreducible i)
    let temperedComparison : rayZeroInduction v₀ ≅ temperedBicone.pt := temperedIso
    let rayTemperedIso (u : Ray) :=
      (rayToFixedZero u).trans ((coarseModuleInverse u).mapIso temperedComparison)
    let rayOuter (u : Ray) := (quaternionicResidualOrdinaryNormalizedData (n + 1) m (cAt u.val)).parameterFunctor
      (rayCharacter u) (originalQuaternionicSymplecticCartanPair (n + 1 + m) (n + 1)).preservesBracket
    letI : CommRing globalCoordinates := inferInstance
    letI : Algebra ℂ globalCoordinates := inferInstance
    letI : Module ℂ globalCoordinates := Algebra.toModule
    letI : HopfAlgebra ℂ globalCoordinates := inferInstance
    let globalToCoarse (u : Ray) : globalCoordinates →ₐc[ℂ] coarseCoordinates u.val :=
      (quaternionicLieCentralizerRestriction (n + 1 + m) (n + 1) (H (cAt u.val))).hom
    let rayOuterEvaluation (u : Ray) :=
      (quaternionicResidualOrdinaryNormalizedData (n + 1) m (cAt u.val)).parameterEvaluation
        (originalQuaternionicSymplecticCartanPair (n + 1 + m) (n + 1)).preservesBracket
          (rayCharacter u) (rayZeroInduction u)
    let rayPartialEvaluation (u : Ray) :
        (chamberFamily u.val positiveChamber).V →ₗ[ℂ] (rayZeroInduction v₀).V :=
      (rayZeroLinear u).comp
        ((rayOuterEvaluation u).comp (GKModule.linearMap (rayStages u).hom))
    -- First deduce the assertion from the two functorial properties of
    -- partial evaluation. We verify both identities at the end.
    refine (fun
      (hRayPartialColinear : ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
        (u : Ray) (c : TauCeti.Comodule ℂ globalCoordinates V),
        letI := c
        letI := (chamberFamily u.val positiveChamber).coaction
        ∀ f : TauCeti.Comodule.Hom ℂ globalCoordinates V (chamberFamily u.val positiveChamber).V,
          (TensorProduct.map ((rayPartialEvaluation u).comp f.toLinearMap) LinearMap.id).comp
            (corestrictRationalComodule (globalToCoarse v₀).toCoalgHom c).coact =
          (rayZeroInduction v₀).coaction.coact.comp ((rayPartialEvaluation u).comp f.toLinearMap))
      (hRayCompositeEvaluation : ∀ u : Ray,
        (quaternionicChamberFibreCoordinates (n + 1) m lam positiveChamber).toLinearMap.comp
            ((rayEvaluation v₀).comp (rayPartialEvaluation u)) =
          quaternionicChamberEvaluation (n + 1) m lam (F.exponentsAt u.val) positiveChamber) ↦ ?_) ?_ ?_
    have hChamberEvaluationInjective {V : Type} [AddCommGroup V] [Module ℂ V]
        (u : Ray) (a : QuaternionicOrdinaryChamber (n + 1)) (c : TauCeti.Comodule ℂ globalCoordinates V) :
        letI := c
        letI := (chamberFamily u.val a).coaction
        ∀ (f g : TauCeti.Comodule.Hom ℂ globalCoordinates V (chamberFamily u.val a).V),
          (∀ z, quaternionicChamberEvaluation (n + 1) m lam (F.exponentsAt u.val) a (f z) =
            quaternionicChamberEvaluation (n + 1) m lam (F.exponentsAt u.val) a (g z)) → f = g := by
      exact quaternionicChamberEvaluation_determines (n + 1) m lam (F.exponentsAt u.val) a V c
    let fixedTemperedProjector (i : Fin temperedSize) : rayZeroInduction v₀ ⟶ rayZeroInduction v₀ :=
      temperedIso.hom ≫ temperedBicone.π i ≫ temperedBicone.ι i ≫ temperedIso.inv
    let rayCoarseProjector (u : Ray) (i : Fin temperedSize) : rayZeroInduction u ⟶ rayZeroInduction u :=
      (rayTemperedIso u).hom ≫ (rayTemperedBicone u).π i ≫
        (rayTemperedBicone u).ι i ≫ (rayTemperedIso u).inv
    let hRayInducedBilimit (u : Ray) :=
      (quaternionicResidualOrdinaryNormalizedData (n + 1) m (cAt u.val)).parameterFunctor_tempered_bilimit
        (rayCharacter u) (originalQuaternionicSymplecticCartanPair (n + 1 + m) (n + 1)).preservesBracket
          (rayTemperedBicone u) (hRayTemperedBilimit u)
    let rayInducedBicone (u : Ray) :=
      let diagram {W : Fin temperedSize → GKModule.{0}
          (originalQuaternionicSymplecticCartanPair (n + 1 + m) (n + 1)).pairCoordinates}
          {b : Bicone W} (_ : b.IsBilimit) := b
      diagram (hRayInducedBilimit u)
    let rayTotalIso (u : Ray) : chamberFamily u.val positiveChamber ≅ (rayInducedBicone u).pt :=
      rayStages u ≪≫ (rayOuter u).mapIso (rayTemperedIso u)
    let rayStandardProjection (u : Ray) (i : Fin temperedSize) :
        chamberFamily u.val positiveChamber ⟶ (rayOuter u).obj (rayTempered u i) :=
      (rayTotalIso u).hom ≫ (rayInducedBicone u).π i
    let rayStandardInclusion (u : Ray) (i : Fin temperedSize) :
        (rayOuter u).obj (rayTempered u i) ⟶ chamberFamily u.val positiveChamber :=
      (rayInducedBicone u).ι i ≫ (rayTotalIso u).inv
    let rayStandardProjector (u : Ray) (i : Fin temperedSize) :
        chamberFamily u.val positiveChamber ⟶ chamberFamily u.val positiveChamber :=
      rayStandardProjection u i ≫ rayStandardInclusion u i
    have hRayStandardSplit (u : Ray) (i : Fin temperedSize) :
        rayStandardInclusion u i ≫ rayStandardProjection u i =
          𝟙 ((rayOuter u).obj (rayTempered u i)) := by
      simp [rayStandardInclusion, rayStandardProjection, rayOuter, rayTempered, Category.assoc]
    have hProjectorImage {C D : Type 1} [Category.{0} C] [Category.{0} D]
        (F : C ⥤ D) {A B X : C} {V : D} (e : A ≅ B) (p : B ⟶ X) (j : X ⟶ B)
        (a : V ≅ F.obj A) :
        ((a.hom ≫ F.map e.hom) ≫ F.map p) ≫ (F.map j ≫ F.map e.inv ≫ a.inv) =
          a.hom ≫ F.map (e.hom ≫ p ≫ j ≫ e.inv) ≫ a.inv := by
      rw [F.map_comp, F.map_comp, F.map_comp]
      simp only [Category.assoc]
    have hRayStandardProjectorFormula (u : Ray) (i : Fin temperedSize) :
        rayStandardProjector u i = (rayStages u).hom ≫
          (rayOuter u).map (rayCoarseProjector u i) ≫ (rayStages u).inv := by
      exact hProjectorImage (rayOuter u) (rayTemperedIso u)
        ((rayTemperedBicone u).π i) ((rayTemperedBicone u).ι i) (rayStages u)
    have hRayCoarseProjectorIntertwines (u : Ray) (i : Fin temperedSize) (z : (rayZeroInduction u).V) :
        rayZeroLinear u (GKModule.linearMap (rayCoarseProjector u i) z) =
          GKModule.linearMap (fixedTemperedProjector i) (rayZeroLinear u z) := by
      exact coordinateTransportLinear_projector (coarsePair u.val) (coarsePair 0)
        (coarseCoordinateMap u) (coarseCoordinateInverse u)
        (coarseLeviEquiv u).symm.toLieHom (coarseLeviEquiv u).toLieHom
        (hCoarseInverseTangent u) (hCoarseInverseAdjoint u)
        (hCoarseReverseTangent u) (hCoarseReverseAdjoint u)
        (hCoarseCoordinateInverseComp u) (coarseLeviEquiv u).symm_apply_apply
        (rayZeroInduction u) (rayZeroInduction v₀) (rayZeroIso u) temperedComparison
        (temperedBicone.π i) (temperedBicone.ι i) z
    have hRayPartialProjector (u : Ray) (i : Fin temperedSize) (z : (chamberFamily u.val positiveChamber).V) :
        rayPartialEvaluation u (GKModule.linearMap (rayStandardProjector u i) z) =
          GKModule.linearMap (fixedTemperedProjector i) (rayPartialEvaluation u z) := by
      exact stagedEvaluation_projector (S := chamberFamily u.val positiveChamber)
        (W := (rayZeroInduction v₀).V)
        (quaternionicResidualOrdinaryNormalizedData (n + 1) m (cAt u.val))
        (originalQuaternionicSymplecticCartanPair (n + 1 + m) (n + 1)).preservesBracket
        (rayCharacter u) (rayZeroInduction u) (rayStages u)
        (rayZeroLinear u) (rayCoarseProjector u i) (GKModule.linearMap (fixedTemperedProjector i))
        (hRayCoarseProjectorIntertwines u i)
        (rayStandardProjector u i) (hRayStandardProjectorFormula u i) z
    have hRayProjectorFrame (u : Ray) (i : Fin temperedSize) :
        letI := (chamberFamily 0 positiveChamber).coaction
        letI := (chamberFamily u.val positiveChamber).coaction
        ∀ j : TauCeti.Comodule.Hom ℂ globalCoordinates
            (chamberFamily 0 positiveChamber).V (chamberFamily u.val positiveChamber).V,
          (∀ z, quaternionicChamberEvaluation (n + 1) m lam (F.exponentsAt u.val) positiveChamber (j z) =
            quaternionicChamberEvaluation (n + 1) m lam (F.exponentsAt 0) positiveChamber z) →
          ∀ z, GKModule.linearMap (rayStandardProjector u i) (j z) =
            j (GKModule.linearMap (rayStandardProjector v₀ i) z) := by
      exact compactEvaluation_intertwines_projectors
        (I := Ray) (J := Fin temperedSize) (W := rayCoefficient.V)
        (U := ⨂[ℂ] i : Fin (n + 1), Sym[ℂ]^(lam i) (ℂ × ℂ))
        (Q := coarsePair 0) (fun t ↦ chamberFamily t.val positiveChamber)
        (rayZeroInduction v₀) (globalToCoarse v₀)
        (fun t ↦ quaternionicChamberEvaluation (n + 1) m lam (F.exponentsAt t.val) positiveChamber)
        (rayEvaluation v₀) (quaternionicChamberFibreCoordinates (n + 1) m lam positiveChamber)
        rayPartialEvaluation
        (fun t ↦ quaternionicChamberEvaluation_determines (n + 1) m lam (F.exponentsAt t.val) positiveChamber)
        (quaternionicCoarseZeroEvaluation_determines (n + 1) m (cAt 0) (rayStage v₀)
          (quaternionicChamberDegrees positiveChamber lam) (hRayRelativeSpan v₀))
        hRayCompositeEvaluation (@hRayPartialColinear)
        rayStandardProjector fixedTemperedProjector hRayPartialProjector v₀ u i
    have hRayStandardLeft (u : Ray) (i : Fin temperedSize)
        (z : ((rayOuter u).obj (rayTempered u i)).V) :
        GKModule.linearMap (rayStandardProjection u i)
            (GKModule.linearMap (rayStandardInclusion u i) z) = z :=
      LinearMap.congr_fun (congrArg GKModule.linearMap (hRayStandardSplit u i)) z
    have hRayStandardInclusionInjective (u : Ray) (i : Fin temperedSize) :
        Function.Injective (GKModule.linearMap (rayStandardInclusion u i)) :=
      Function.LeftInverse.injective (hRayStandardLeft u i)
    have hBiconeTotal {A g : Type} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
        {P : PairCoordinates A g} {I : Type} [Fintype I] {W : I → GKModule.{0} P}
        (b : Bicone W) (hb : b.IsBilimit) (z : b.pt.V) :
        (∑ i, GKModule.linearMap (b.ι i) (GKModule.linearMap (b.π i) z)) = z := by
      let ev : (b.pt ⟶ b.pt) →+ b.pt.V :=
        { toFun := fun f ↦ GKModule.linearMap f z
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      have h := congrArg ev (IsBilimit.total hb)
      rw [map_sum] at h
      exact h
    have hBiconeNonzero {A g : Type} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
        {P : PairCoordinates A g} {I : Type} [Fintype I] {W : I → GKModule.{0} P}
        (b : Bicone W) (hb : b.IsBilimit) {X : GKModule.{0} P} (e : X ≅ b.pt)
        {U : Type} [AddCommGroup U] [Module ℂ U] (f : U →ₗ[ℂ] X.V) (hf : f ≠ 0) :
        ∃ i, (GKModule.linearMap (e.hom ≫ b.π i)).comp f ≠ 0 := by
      by_contra! hzero
      apply hf
      refine LinearMap.ext fun z ↦ ?_
      have hinj : Function.Injective (GKModule.linearMap e.hom) :=
        (GKModule.forgetLinear.mapIso e).toLinearEquiv.injective
      change f z = 0
      apply hinj
      rw [map_zero]
      refine (hBiconeTotal b hb _).symm.trans (Finset.sum_eq_zero ?_)
      intro i _
      have h : GKModule.linearMap (b.π i) (GKModule.linearMap e.hom (f z)) = 0 :=
        LinearMap.congr_fun (hzero i) z
      rw [h, map_zero]
    have hFrames (v : ℝ) (a : QuaternionicOrdinaryChamber (n + 1)) :
        letI := (chamberFamily 0 a).coaction
        letI := (chamberFamily v a).coaction
        ∃ j : TauCeti.Comodule.Hom ℂ
            (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1))
            (chamberFamily 0 a).V (chamberFamily v a).V,
          Function.Bijective j ∧ ∀ z,
            quaternionicChamberEvaluation (n + 1) m lam (F.exponentsAt v) a (j z) =
              quaternionicChamberEvaluation (n + 1) m lam (F.exponentsAt 0) a z := by
      letI := (chamberFamily 0 a).coaction
      letI := (chamberFamily v a).coaction
      refine (quaternionicResidualOrdinaryStandardModule_exists_compactEquiv
        (n + 1) m (quaternionicChamberDegrees a lam)
        (quaternionicChamberExponents a (F.exponentsAt 0))
        (quaternionicChamberExponents a (F.exponentsAt v))).elim fun j hj ↦ ?_
      exact ⟨j, hj.1, fun z ↦ congrArg (quaternionicChamberFibreCoordinates (n + 1) m lam a) (hj.2 z)⟩
    letI := δ.action
    letI := (chamberFamily 0 positiveChamber).coaction
    obtain ⟨lowestEmbedding, hLowestEmbedding⟩ := (hLowestInChamber 0 positiveChamber).1
    let zeroComponent (i : Fin temperedSize) :=
      (GKModule.linearMap (rayStandardProjection v₀ i)).comp lowestEmbedding.toLinearMap
    have hZeroComponent : ∃ i : Fin temperedSize, zeroComponent i ≠ 0 :=
      hBiconeNonzero (rayInducedBicone v₀) (hRayInducedBilimit v₀) (rayTotalIso v₀)
        lowestEmbedding.toLinearMap hLowestEmbedding
    obtain ⟨selectedIndex, hSelectedComponentZero⟩ := hZeroComponent
    have hSelectedOccurs (u : Ray) :
        δ.Occurs ((rayOuter u).obj (rayTempered u selectedIndex)).coaction := by
      letI := δ.action
      letI := (chamberFamily 0 positiveChamber).coaction
      letI := (chamberFamily u.val positiveChamber).coaction
      letI := ((rayOuter u).obj (rayTempered u selectedIndex)).coaction
      obtain ⟨j, hj, he⟩ := hFrames u.val positiveChamber
      let component :=
        (GKModule.toComoduleHom (GKModule.morphism_intertwines (rayStandardProjection u selectedIndex))).comp
          (j.comp lowestEmbedding)
      refine ⟨component, ?_⟩
      intro hzero
      apply hSelectedComponentZero
      apply LinearMap.ext
      intro z
      let i := GKModule.linearMap (rayStandardInclusion u selectedIndex)
      let i₀ := GKModule.linearMap (rayStandardInclusion v₀ selectedIndex)
      have hz : GKModule.linearMap (rayStandardProjection u selectedIndex) (j (lowestEmbedding z)) = 0 :=
        LinearMap.congr_fun hzero z
      apply hRayStandardInclusionInjective v₀ selectedIndex
      apply hj.1
      exact ((hRayProjectorFrame u selectedIndex j he (lowestEmbedding z)).symm.trans
        ((congrArg i hz).trans (map_zero i))).trans
          ((congrArg j (map_zero i₀)).trans (map_zero j)).symm
    have hSelectedLowest (u : Ray) :
        (originalQuaternionicCompactWeightData (n + 1 + m) (n + 1)).IsLowest
          ((rayOuter u).obj (rayTempered u selectedIndex)).coaction δ := by
      obtain ⟨_, weight, hWeight, hMinimal⟩ := hLowestInChamber u.val positiveChamber
      refine ⟨hSelectedOccurs u, weight, hWeight, ?_⟩
      intro σ weight' hσ hWeight'
      refine hMinimal σ weight' ?_ hWeight'
      letI := ((rayOuter u).obj (rayTempered u selectedIndex)).coaction
      letI := (chamberFamily u.val positiveChamber).coaction
      letI := σ.action
      obtain ⟨g, hg⟩ := hσ
      let j := GKModule.toComoduleHom (GKModule.morphism_intertwines (rayStandardInclusion u selectedIndex))
      refine ⟨j.comp g, fun hzero ↦ hg ?_⟩
      apply LinearMap.ext
      intro z
      apply hRayStandardInclusionInjective u selectedIndex
      exact (DFunLike.congr_fun hzero z).trans (map_zero j).symm
    let selectedZero : Ray := v₀
    let selectedSummand (u : Ray) := (rayOuter u).obj (rayTempered u selectedIndex)
    let selectedInitial := selectedSummand selectedZero
    have hProjectedBijective {X Y U V : Type} (j : X → Y) (hj : Function.Bijective j)
        (i₀ : U → X) (p₀ : X → U) (i : V → Y) (p : Y → V)
        (h₀ : Function.LeftInverse p₀ i₀) (h : Function.LeftInverse p i)
        (hf : ∀ x, i (p (j x)) = j (i₀ (p₀ x))) :
        Function.Bijective (fun z ↦ p (j (i₀ z))) ∧
          ∀ z, i (p (j (i₀ z))) = j (i₀ z) := by
      have hi (z : U) : i (p (j (i₀ z))) = j (i₀ z) := by rw [hf, h₀ z]
      refine ⟨⟨?_, ?_⟩, hi⟩
      · intro x y hxy
        exact h₀.injective (hj.1 ((hi x).symm.trans ((congrArg i hxy).trans (hi y))))
      · intro y
        obtain ⟨x, hx⟩ := hj.2 (i y)
        refine ⟨p₀ x, h.injective ?_⟩
        change i (p (j (i₀ (p₀ x)))) = i y
        rw [hi, ← hf, hx, h y]
    have hSelectedCompactFrame (u : Ray) :
        letI := (chamberFamily 0 positiveChamber).coaction
        letI := (chamberFamily u.val positiveChamber).coaction
        letI : TauCeti.Comodule ℂ globalCoordinates selectedInitial.V := selectedInitial.coaction
        letI : TauCeti.Comodule ℂ globalCoordinates (selectedSummand u).V := (selectedSummand u).coaction
        ∃ (j : TauCeti.Comodule.Hom ℂ globalCoordinates
              (chamberFamily 0 positiveChamber).V (chamberFamily u.val positiveChamber).V)
          (a : TauCeti.Comodule.Hom ℂ globalCoordinates
              selectedInitial.V
              (selectedSummand u).V),
          Function.Bijective j ∧
          (∀ z, quaternionicChamberEvaluation (n + 1) m lam (F.exponentsAt u.val) positiveChamber (j z) =
            quaternionicChamberEvaluation (n + 1) m lam (F.exponentsAt 0) positiveChamber z) ∧
          Function.Bijective a ∧
          ∀ z, GKModule.linearMap (rayStandardInclusion u selectedIndex) (a z) =
            j (GKModule.linearMap (rayStandardInclusion selectedZero selectedIndex) z) := by
      letI := (chamberFamily 0 positiveChamber).coaction
      letI := (chamberFamily u.val positiveChamber).coaction
      letI : TauCeti.Comodule ℂ globalCoordinates selectedInitial.V := selectedInitial.coaction
      letI : TauCeti.Comodule ℂ globalCoordinates (selectedSummand u).V := (selectedSummand u).coaction
      refine (hFrames u.val positiveChamber).elim fun j hj' ↦ ?_
      have hj := hj'.1
      have hev := hj'.2
      let i₀ := GKModule.toComoduleHom (GKModule.morphism_intertwines (rayStandardInclusion selectedZero selectedIndex))
      let p := GKModule.toComoduleHom (GKModule.morphism_intertwines (rayStandardProjection u selectedIndex))
      let a := p.comp (j.comp i₀)
      refine ⟨j, a, hj, hev, ?_⟩
      exact hProjectedBijective j hj
        (GKModule.linearMap (rayStandardInclusion selectedZero selectedIndex))
        (GKModule.linearMap (rayStandardProjection selectedZero selectedIndex))
        (GKModule.linearMap (rayStandardInclusion u selectedIndex))
        (GKModule.linearMap (rayStandardProjection u selectedIndex))
        (hRayStandardLeft selectedZero selectedIndex) (hRayStandardLeft u selectedIndex)
        (hRayProjectorFrame u selectedIndex j hev)
    letI : ∀ (V W : Type) [AddCommGroup V] [Module ℂ V]
        [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ globalCoordinates V]
        [TauCeti.Comodule ℂ globalCoordinates W],
        AddCommGroup (TauCeti.Comodule.Hom ℂ globalCoordinates V W) :=
      fun _ _ _ _ _ _ _ _ ↦ Module.addCommMonoidToAddCommGroup ℂ
    let selectedNeutral (u : Ray) :=
      rayStandardInclusion u selectedIndex ≫
        KS.operator u.val positiveChamber leviOpposite (hPositiveForward u leviOpposite)
    let selectedNeutralMultiplicity
        (σ : CompactType (quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1))) (u : Ray) :
        letI := σ.action
        letI := ((rayOuter u).obj (rayTempered u selectedIndex)).coaction
        letI := (chamberFamily u.val leviOpposite).coaction
        TauCeti.Comodule.Hom ℂ globalCoordinates (Fin σ.dim → ℂ)
            ((rayOuter u).obj (rayTempered u selectedIndex)).V →ₗ[ℂ]
          TauCeti.Comodule.Hom ℂ globalCoordinates (Fin σ.dim → ℂ)
            (chamberFamily u.val leviOpposite).V := by
      letI := σ.action
      letI := ((rayOuter u).obj (rayTempered u selectedIndex)).coaction
      letI := (chamberFamily u.val leviOpposite).coaction
      exact RationalComodule.postcompose
        (GKModule.toComoduleHom (GKModule.morphism_intertwines (selectedNeutral u)))
    have hPostcomposeRank {X Y U V W : Type}
        [AddCommGroup X] [Module ℂ X] [TauCeti.Comodule ℂ globalCoordinates X]
        [AddCommGroup Y] [Module ℂ Y] [TauCeti.Comodule ℂ globalCoordinates Y]
        [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ globalCoordinates U]
        [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ globalCoordinates V]
        [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ globalCoordinates W]
        [FiniteDimensional ℂ W]
        (q₀ : TauCeti.Comodule.Hom ℂ globalCoordinates X Y)
        (q : TauCeti.Comodule.Hom ℂ globalCoordinates U V)
        (a : TauCeti.Comodule.Hom ℂ globalCoordinates X U)
        (k : TauCeti.Comodule.Hom ℂ globalCoordinates Y V)
        (ha : Function.Bijective a) (hk : Function.Bijective k)
        (h : ∀ z, k (q₀ z) = q (a z)) :
        Module.finrank ℂ (RationalComodule.postcompose (U := W) q).range =
          Module.finrank ℂ (RationalComodule.postcompose (U := W) q₀).range := by
      let A := RationalComodule.postcompose (U := W) q₀
      let B := RationalComodule.postcompose (U := W) q
      let R := LinearEquiv.ofBijective (RationalComodule.postcompose (U := W) a)
        ⟨RationalComodule.postcompose_injective a ha.1,
          RationalComodule.postcompose_surjective hred a ha.2⟩
      let T := LinearEquiv.ofBijective (RationalComodule.postcompose (U := W) k)
        ⟨RationalComodule.postcompose_injective k hk.1,
          RationalComodule.postcompose_surjective hred k hk.2⟩
      have hComm : T.toLinearMap.comp A = LinearMap.id.comp (B.comp R.toLinearMap) :=
        LinearMap.ext fun f ↦ TauCeti.Comodule.Hom.ext fun z ↦ h (f z)
      exact (sortedFactorizationRangeEquiv A B LinearMap.id R T hComm
        (fun _ _ _ _ h ↦ h)).finrank_eq
    have hSelectedNeutralRankConstant
        (σ : CompactType (quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1))) (u : Ray) :
        Module.finrank ℂ (selectedNeutralMultiplicity σ u).range =
          Module.finrank ℂ (selectedNeutralMultiplicity σ v₀).range := by
      letI := σ.action
      letI := (chamberFamily 0 positiveChamber).coaction
      letI := (chamberFamily u.val positiveChamber).coaction
      letI := (chamberFamily 0 leviOpposite).coaction
      letI := (chamberFamily u.val leviOpposite).coaction
      letI : TauCeti.Comodule ℂ globalCoordinates selectedInitial.V := selectedInitial.coaction
      letI : TauCeti.Comodule ℂ globalCoordinates (selectedSummand u).V := (selectedSummand u).coaction
      refine (hSelectedCompactFrame u).elim fun j hj ↦ ?_
      refine hj.elim fun a ha' ↦ ?_
      have hev := ha'.2.1
      have ha := ha'.2.2.1
      have hia := ha'.2.2.2
      refine (hFrames u.val leviOpposite).elim fun k hk' ↦ ?_
      have hk := hk'.1
      have hke := hk'.2
      have hNeutral (z : (chamberFamily 0 positiveChamber).V) :
          GKModule.linearMap
              (KS.operator u.val positiveChamber leviOpposite (hPositiveForward u _)) (j z) =
            k (GKModule.linearMap
              (KS.operator 0 positiveChamber leviOpposite (hPositiveForward selectedZero _)) z) := by
        refine hKSfixed 0 u.val positiveChamber leviOpposite
          (hPositiveForward selectedZero _) (hPositiveForward u _) ?_ j k hev hke z
        intro p q hpq hqp
        have hp := hParameter u.val p
        rw [hLeviComplementCentral p q hpq hqp] at hp
        exact ((congrArg₂ (fun x y : ℝ ↦ x - y) (hParameter u.val q) hp).trans
          (add_sub_add_right_eq_sub _ _ _)).symm
      refine hPostcomposeRank (W := Fin σ.dim → ℂ)
        (GKModule.toComoduleHom (GKModule.morphism_intertwines (selectedNeutral selectedZero)))
        (GKModule.toComoduleHom (GKModule.morphism_intertwines (selectedNeutral u)))
        a k ha hk ?_
      have commutes {X X' Y Y' Z Z' : Type}
          (i : X → Y) (i' : X' → Y') (j : Y → Y') (f : Y → Z) (f' : Y' → Z')
          (a : X → X') (k : Z → Z')
          (hi : ∀ z, i' (a z) = j (i z)) (hf : ∀ z, f' (j z) = k (f z)) :
          ∀ z, k (f (i z)) = f' (i' (a z)) :=
        fun z ↦ (hf (i z)).symm.trans (congrArg f' (hi z).symm)
      exact commutes
        (GKModule.linearMap (rayStandardInclusion selectedZero selectedIndex))
        (GKModule.linearMap (rayStandardInclusion u selectedIndex)) j
        (GKModule.linearMap (KS.operator 0 positiveChamber leviOpposite (hPositiveForward selectedZero _)))
        (GKModule.linearMap (KS.operator u.val positiveChamber leviOpposite (hPositiveForward u _)))
        a k hia hNeutral
    have hChamberLowestMultiplicity (v : ℝ) (a : QuaternionicOrdinaryChamber (n + 1)) :
        letI := δ.action
        letI := (chamberFamily v a).coaction
        Module.finrank ℂ (TauCeti.Comodule.Hom ℂ globalCoordinates
          (Fin δ.dim → ℂ) (chamberFamily v a).V) = 1 := by
      letI := δ.action
      letI := (chamberFamily v (quaternionicIdentityChamber (n + 1))).coaction
      letI := (chamberFamily v a).coaction
      obtain ⟨j, hj⟩ := hKScompact v (quaternionicIdentityChamber (n + 1)) a
      let post := RationalComodule.postcompose (U := Fin δ.dim → ℂ) j
      have hpost : Function.Bijective post :=
        ⟨RationalComodule.postcompose_injective j hj.1,
          RationalComodule.postcompose_surjective hred j hj.2⟩
      have hm : Module.finrank ℂ (TauCeti.Comodule.Hom ℂ globalCoordinates
          (Fin δ.dim → ℂ) (chamberFamily v (quaternionicIdentityChamber (n + 1))).V) = 1 := by
        exact (congrArg (fun M : GKModule.{0}
            (originalQuaternionicSymplecticCartanPair (n + 1 + m) (n + 1)).pairCoordinates ↦
          letI := M.coaction
          Module.finrank ℂ (TauCeti.Comodule.Hom ℂ globalCoordinates
            (Fin δ.dim → ℂ) M.V) = 1) (hIdentity v)).mpr (hlowest (F.exponentsAt v)).2
      exact (LinearEquiv.ofBijective post hpost).finrank_eq.symm.trans hm
    let selectedLong (u : Ray) := rayStandardInclusion u selectedIndex ≫
      KS.operator u.val positiveChamber (quaternionicOppositeChamber (n + 1) positiveChamber)
        (hPositiveForward u _)
    refine (fun (hSelectedLongPositive : ∀ u : Ray, SectionThree.PositiveLanglandsImage
        (originalQuaternionicCompactWeightData (n + 1 + m) (n + 1)) (selectedLong u)) ↦ ?_) ?_
    have hSelectedLongLowestNonzero (u : Ray) :
        letI := δ.action
        letI := ((rayOuter u).obj (rayTempered u selectedIndex)).coaction
        letI := (chamberFamily u.val (quaternionicOppositeChamber (n + 1) positiveChamber)).coaction
        ∃ f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ)
            ((rayOuter u).obj (rayTempered u selectedIndex)).V,
          (GKModule.toComoduleHom (GKModule.morphism_intertwines (selectedLong u))).comp f ≠ 0 := by
      letI := δ.action
      letI := ((rayOuter u).obj (rayTempered u selectedIndex)).coaction
      letI := (chamberFamily u.val (quaternionicOppositeChamber (n + 1) positiveChamber)).coaction
      let Q := GKModule.intertwinerImage (selectedLong u)
      letI := Q.coaction
      let q := GKModule.toComoduleHom
        (GKModule.morphism_intertwines (GKModule.intertwinerToImage (selectedLong u)))
      obtain ⟨fQ, hfQ⟩ := (hSelectedLongPositive u).retainsLowest δ (hSelectedLowest u)
      obtain ⟨f, hf⟩ := RationalComodule.postcompose_surjective hred q
        (GKModule.intertwinerToImage_surjective (selectedLong u)) fQ
      refine ⟨f, ?_⟩
      intro hzero
      apply hfQ
      apply LinearMap.ext
      intro z
      have hz := DFunLike.congr_fun hf z
      change q (f z) = fQ z at hz
      exact hz.symm.trans (Subtype.ext (DFunLike.congr_fun hzero z))
    have hRootLowestNonzero (u : Ray) (a b : QuaternionicOrdinaryChamber (n + 1))
        (h : KS.regular u.val a b) :
        letI := δ.action
        letI := (chamberFamily u.val a).coaction
        letI := (chamberFamily u.val b).coaction
        ∃ f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily u.val a).V,
          (GKModule.toComoduleHom (GKModule.morphism_intertwines
            (KS.operator u.val a b h))).comp f ≠ 0 := by
      letI := δ.action
      letI := ((rayOuter u).obj (rayTempered u selectedIndex)).coaction
      letI := (chamberFamily u.val positiveChamber).coaction
      letI := (chamberFamily u.val a).coaction
      letI := (chamberFamily u.val b).coaction
      letI := (chamberFamily u.val (quaternionicOppositeChamber (n + 1) positiveChamber)).coaction
      obtain ⟨f, hf⟩ := hSelectedLongLowestNonzero u
      let fromPositive := KS.operator u.val positiveChamber a (hPositiveForward u a)
      let toOpposite := KS.operator u.val b (quaternionicOppositeChamber (n + 1) positiveChamber)
        (hPositiveBackward u b)
      let fA := (GKModule.toComoduleHom (GKModule.morphism_intertwines fromPositive)).comp
        ((GKModule.toComoduleHom
          (GKModule.morphism_intertwines (rayStandardInclusion u selectedIndex))).comp f)
      have hFactor : selectedLong u =
          rayStandardInclusion u selectedIndex ≫ fromPositive ≫ KS.operator u.val a b h ≫ toOpposite := by
        dsimp only [selectedLong, fromPositive, toOpposite]
        rw [KS.cocycle u.val positiveChamber b (quaternionicOppositeChamber (n + 1) positiveChamber)
            (hPositiveForward u b) (hPositiveBackward u b) (hPositiveForward u _),
          KS.cocycle u.val positiveChamber a b (hPositiveForward u a) h (hPositiveForward u b)]
        simp only [Category.assoc]
      refine ⟨fA, ?_⟩
      intro hzero
      apply hf
      apply TauCeti.Comodule.Hom.ext
      intro z
      have hz := DFunLike.congr_fun hzero z
      change GKModule.linearMap (KS.operator u.val a b h)
        (GKModule.linearMap fromPositive
          (GKModule.linearMap (rayStandardInclusion u selectedIndex) (f z))) = 0 at hz
      change GKModule.linearMap (selectedLong u) (f z) = 0
      rw [hFactor]
      change GKModule.linearMap toOpposite
        (GKModule.linearMap (KS.operator u.val a b h)
          (GKModule.linearMap fromPositive
            (GKModule.linearMap (rayStandardInclusion u selectedIndex) (f z)))) = 0
      rw [hz, map_zero]
    have hSelectedLongImageIso (u : Ray) :
        Nonempty (GKModule.intertwinerImage (selectedLong u) ≅ J u.val) := by
      let Q := GKModule.intertwinerImage (selectedLong u)
      have hQsub : GKModule.IsSubquotient Q (chamberFamily u.val positiveChamber) :=
        ⟨(rayOuter u).obj (rayTempered u selectedIndex),
          rayStandardInclusion u selectedIndex, GKModule.intertwinerToImage (selectedLong u),
          hRayStandardInclusionInjective u selectedIndex,
          GKModule.intertwinerToImage_surjective (selectedLong u)⟩
      exact GKModule.nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
        (quaternionicCompactProductAlgebraicPointsSeparate (n + 1 + m) (n + 1)) hred
        (hSelectedLongPositive u).irreducible (hJ u.val).1 hQsub
        (hSelectedInChamber u.val positiveChamber) δ.action δ.simple.2
        ((hSelectedLongPositive u).retainsLowest δ (hSelectedLowest u))
        (hJ u.val).2.2.2.1 (hChamberLowestMultiplicity u.val positiveChamber)
    have hPositiveImage (t : Ray) :
        let a := positiveChamber
        let X := chamberFamily t.val a
        let degrees := quaternionicChamberDegrees a lam
        let c := quaternionicChamberExponents a (F.exponentsAt t.val)
        let Yopp := quaternionicResidualOrdinaryStandardModule (n + 1) m degrees (-c)
        ∃ A : X ⟶ Yopp, Nonempty (GKModule.intertwinerImage A ≅ J t.val) := by
      intro a X degrees c Yopp
      have hneg : quaternionicChamberExponents (quaternionicOppositeChamber (n + 1) a)
          (F.exponentsAt t.val) = -c := by
        funext j
        simp only [quaternionicOppositeChamber, quaternionicChamberExponents, c,
          Pi.neg_apply, Units.val_neg, Int.cast_neg, neg_mul]
      have hOpposite : chamberFamily t.val (quaternionicOppositeChamber (n + 1) a) = Yopp :=
        congrArg (quaternionicResidualOrdinaryStandardModule (n + 1) m degrees) hneg
      let p := rayStandardProjection t selectedIndex
      let e := eqToIso hOpposite
      have hp : Function.Surjective (GKModule.linearMap p) :=
        fun z ↦ ⟨GKModule.linearMap (rayStandardInclusion t selectedIndex) z,
          hRayStandardLeft t selectedIndex z⟩
      have hImage {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
          {P : PairCoordinates A g} {X S Y V J : GKModule.{0} P}
          (p : X ⟶ S) (b : S ⟶ Y) (e : Y ≅ V)
          (hp : Function.Surjective (GKModule.linearMap p))
          (hb : Nonempty (GKModule.intertwinerImage b ≅ J)) :
          ∃ a : X ⟶ V, Nonempty (GKModule.intertwinerImage a ≅ J) := by
        let i := Classical.choose (GKModule.exists_intertwinerImageIso_of_factorization
          p b e.hom hp ((GKModule.forgetLinear.mapIso e).toLinearEquiv.injective))
        exact ⟨p ≫ b ≫ e.hom, ⟨i ≪≫ Classical.choice hb⟩⟩
      exact hImage p (selectedLong t) e hp (hSelectedLongImageIso t)
    have hDomains (t : Ray) :
        ∃ (N : Subrepresentation ρ) (q : N.toRepresentation.IntertwiningMap («γ» t.val)),
          Function.Surjective q ∧
          ∃ hU : ∀ u : isotypic «μ» ρ, u.val ∈ N.toSubmodule,
            ∃ hN : ∀ (C : UniversalEnvelopingAlgebra ℂ g) z,
                z ∈ N.toSubmodule → lift ℂ (π t.val) C z ∈ N.toSubmodule,
              ∀ C (z : N.toSubmodule),
                q ⟨lift ℂ (π t.val) C z.val, hN C z.val z.property⟩ =
                  lift ℂ (J t.val).action C (q z) := by
      refine (hJ t.val).2.2.2.2.2.elim fun M hM ↦ ?_
      refine hM.elim fun i hi ↦ ?_
      refine hi.elim fun q hq ↦ ?_
      refine hq.2.2.elim fun jM hjM ↦ ?_
      refine hjM.2.2.elim fun N hN ↦ ?_
      refine hN.elim fun q₀ hq₀ ↦ ?_
      refine hq₀.2.elim fun hU hstable ↦ ?_
      exact ⟨N, q₀, hq₀.1, (fun u ↦ hU u.property), hstable.2.2⟩
    choose N q hSurjective hU hN hQuotient using hDomains
    have hPointOccurs (t : Ray) : Occurs «μ» («γ» t.val) := by
      obtain ⟨f, hf⟩ := (hJ t.val).2.2.2.1
      let fK := restrictionHomEquiv κ hsep δ.action (J t.val).coaction f
      refine ⟨fK, ?_⟩
      intro hz
      exact hf (congrArg Representation.IntertwiningMap.toLinearMap hz)
    have hSurvivingVector {L D V W : Type} [Group L] [AddCommGroup D] [Module ℂ D]
        [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
        (ξ : Representation ℂ L D) (α : Representation ℂ L V) (β : Representation ℂ L W)
        [IsSemisimpleRepresentation α] (p : α.IntertwiningMap β)
        (hp : Function.Surjective p) (hocc : ClassicalFPP.Occurs ξ β) :
        ∃ z : isotypic ξ α, p z.val ≠ 0 := by
      letI : IsSemisimpleModule (MonoidAlgebra ℂ L) α.asModule :=
        (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule α).mp inferInstance
      obtain ⟨f, hf⟩ := hocc
      obtain ⟨j, hj⟩ := IsSemisimpleModule.lifting_property
        (Representation.IntertwiningMap.equivLinearMapAsModule _ _ p) hp
        (Representation.IntertwiningMap.equivLinearMapAsModule _ _ f)
      let i := (Representation.IntertwiningMap.equivLinearMapAsModule ξ α).symm j
      obtain ⟨u, hu⟩ : ∃ u, f u ≠ 0 := by
        by_contra! hz
        exact hf (Representation.IntertwiningMap.ext (LinearMap.ext hz))
      refine ⟨⟨i u, ⟨i ⊗ₜ[ℂ] u, rfl⟩⟩, ?_⟩
      have hpu : p (i u) = f u := LinearMap.congr_fun hj u
      exact fun h ↦ hu (hpu.symm.trans h)
    have hFormFromPairing {L C K D : Type} [LieRing L] [LieAlgebra ℝ L]
        [CommRing C] [HopfAlgebra ℂ C] [Group K]
        [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
        {P : PairCoordinates C (ℂ ⊗[ℝ] L)}
        (ε : K →* WithConv (C →ₐ[ℂ] ℂ))
        (hε : SeparatingPointFamily (fun k ↦ (ε k).ofConv))
        (ξ : Representation ℂ K D) [IsIrreducible ξ]
        (p : D →ₗ⋆[ℂ] D →ₗ[ℂ] ℂ) (hp : p.IsSymm) (hpos : ∀ x ≠ 0, 0 < (p x x).re)
        (hpinv : ∀ k x y, p (ξ k x) (ξ k y) = p x y)
        (X Z Q : GKModule.{0} P)
        [IsSemisimpleRepresentation ((pointRepresentation X.coaction).comp ε)]
        (hm : Module.finrank ℂ (Representation.IntertwiningMap ξ
          ((pointRepresentation X.coaction).comp ε)) = 1)
        (hQ : Q.IsIrreducible)
        (hocc : ClassicalFPP.Occurs ξ ((pointRepresentation Q.coaction).comp ε))
        (hpair : Nonempty (OrdinaryKnappSteinOppositePairing P ε X Z))
        (himage : ∃ A : X ⟶ Z, Nonempty (GKModule.intertwinerImage A ≅ Q)) :
        ∃ H : Q.V →ₗ⋆[ℂ] Q.V →ₗ[ℂ] ℂ,
          H.IsSymm ∧ H.Nondegenerate ∧
          (∀ k z z', H (((pointRepresentation Q.coaction).comp ε) k z)
            (((pointRepresentation Q.coaction).comp ε) k z') = H z z') ∧
          ∀ C z z', H (lift ℂ Q.action C z) z' =
            H z (lift ℂ Q.action (complexEnvelopingAdjoint L C) z') := by
      obtain ⟨oppositePairing⟩ := hpair
      obtain ⟨A, ⟨e⟩⟩ := himage
      let qQ := GKModule.intertwinerToImage A
      let qJ := qQ ≫ e.hom
      have heBij : Function.Bijective (GKModule.linearMap e.hom) :=
        (GKModule.forgetLinear.mapIso e).toLinearEquiv.bijective
      have hqJ : Function.Surjective (GKModule.linearMap qJ) :=
        heBij.2.comp (GKModule.intertwinerToImage_surjective A)
      have hkerJ : (GKModule.linearMap A).ker = (GKModule.linearMap qJ).ker := by
        dsimp only [qJ]
        rw [GKModule.linearMap_comp,
          LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr heBij.1)]
        exact (GKModule.ker_intertwinerToImage A).symm
      let ρX := (pointRepresentation X.coaction).comp ε
      have hSurvives : ∃ z : isotypic ξ ρX, GKModule.linearMap A z.val ≠ 0 := by
        refine (hSurvivingVector ξ ρX _ (GKModule.restrictMorphism ε qJ)
          hqJ hocc).elim fun z hz ↦ ⟨z, ?_⟩
        intro hzero
        apply hz
        change GKModule.linearMap qJ z.val = 0
        apply LinearMap.mem_ker.mp
        rw [← hkerJ]
        exact LinearMap.mem_ker.mpr hzero
      refine (SectionThree.prescribedQuotientForm_of_algebraic_lowest_normalization
          ε A qJ hqJ hkerJ ξ p hp hpos hpinv
          oppositePairing.mixed oppositePairing.separating
          oppositePairing.reference oppositePairing.reference_symmetric
          oppositePairing.compactEquiv oppositePairing.normalization
          (SectionThree.isSimpleModule_of_irreducible_pair Q ε hε hQ)
          (fun k Z z ↦ GKModule.atPoint_action Q (ε k).ofConv Z z)
          oppositePairing.compact_invariant oppositePairing.real_invariant hm hSurvives).elim
            fun H hH ↦ ?_
      refine ⟨H, hH.1.1, hH.2.1, hH.1.2.1, ?_⟩
      exact sesquilinear_envelopingAdjoint_of_real_invariance
        Q.action Q.action H hH.1.2.2
    have hNormalizedImage {K L D V W : Type} [Group K] [LieRing L] [LieAlgebra ℝ L]
        [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
        [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
        (ξ : Representation ℂ K D) [IsIrreducible ξ]
        (α : Representation ℂ K V) [IsSemisimpleRepresentation α]
        (β : Representation ℂ K W) [IsSemisimpleRepresentation β]
        (π₀ : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ W)
        (hm : Module.finrank ℂ (Representation.IntertwiningMap ξ α) = 1)
        (B₀ : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hs : B₀.IsSymm) (hp : ∀ x ≠ 0, 0 < (B₀ x x).re)
        (hi : ∀ k x y, B₀ (α k x) (α k y) = B₀ x y)
        (S : Subrepresentation α) (p : S.toRepresentation.IntertwiningMap β)
        (hsurj : Function.Surjective p)
        (hsub : ∀ u : isotypic ξ α, u.val ∈ S.toSubmodule)
        (hocc : ClassicalFPP.Occurs ξ β)
        (hform : ∃ H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ, H.IsSymm ∧ H.Nondegenerate ∧
          (∀ k z z', H (β k z) (β k z') = H z z') ∧
          ∀ C z z', H (lift ℂ π₀ C z) z' =
            H z (lift ℂ π₀ (complexEnvelopingAdjoint L C) z')) :
        ∃ H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ, H.IsSymm ∧ H.SeparatingLeft ∧
          (∀ k z z', H (β k z) (β k z') = H z z') ∧
          (∀ C z z', H (lift ℂ π₀ C z) z' =
            H z (lift ℂ π₀ (complexEnvelopingAdjoint L C) z')) ∧
          ∀ u w : isotypic ξ α,
            H (p ⟨u.val, hsub u⟩) (p ⟨w.val, hsub w⟩) = B₀ u.val w.val := by
      obtain ⟨H, hSymmetric, hNondegenerate, hInvariant, hAdjoint⟩ := hform
      let : InnerProductSpace.Core ℂ V := positiveHermitianCore B₀ hs hp
      let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
      let : InnerProductSpace ℂ V := InnerProductSpace.ofCore inferInstance
      have hinner (z z' : V) : inner ℂ z z' = B₀ z z' := rfl
      obtain ⟨f, hf⟩ := hocc
      obtain ⟨hU', r, hr, hNormalized⟩ := exists_normalized_selected_lowest_type
        ξ α β hm (by simpa only [hinner] using hi) S p hsurj f hf
        H hSymmetric hNondegenerate hInvariant
      refine ⟨(r : ℂ) • H, ?_, ?_, ?_, ?_, ?_⟩
      · constructor
        intro z z'
        change (starRingEnd ℂ) ((r : ℂ) * H z z') = (r : ℂ) * H z' z
        rw [map_mul]
        have hrstar : (starRingEnd ℂ) (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
        rw [hrstar]
        exact congrArg (fun z : ℂ ↦ (r : ℂ) * z) (hSymmetric.eq z z')
      · intro z hz
        apply hNondegenerate.1 z
        intro z'
        have he := hz z'
        change (r : ℂ) * H z z' = 0 at he
        exact (mul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr hr)
      · intro k z z'
        change (r : ℂ) * H (β k z) (β k z') = (r : ℂ) * H z z'
        rw [hInvariant]
      · intro C z z'
        change (r : ℂ) * H (lift ℂ π₀ C z) z' =
          (r : ℂ) * H z (lift ℂ π₀ (complexEnvelopingAdjoint L C) z')
        rw [hAdjoint]
      · intro u w
        simpa only [hinner] using hNormalized u w
    have hHermitian (t : Ray) :
        ∃ H : (J t.val).V →ₗ⋆[ℂ] (J t.val).V →ₗ[ℂ] ℂ,
          H.IsSymm ∧ H.Nondegenerate ∧
          (∀ k z z', H («γ» t.val k z) («γ» t.val k z') = H z z') ∧
          ∀ C z z', H (lift ℂ (J t.val).action C z) z' =
            H z (lift ℂ (J t.val).action (complexEnvelopingAdjoint g₀ C) z') := by
      let a := positiveChamber
      let X := chamberFamily t.val a
      let degrees := quaternionicChamberDegrees a lam
      let c := quaternionicChamberExponents a (F.exponentsAt t.val)
      let Yopp := quaternionicResidualOrdinaryStandardModule (n + 1) m degrees (-c)
      letI : IsSemisimpleRepresentation ((pointRepresentation X.coaction).comp κ) :=
        hCompactSemisimple X.coaction
      have hmX : Module.finrank ℂ (Representation.IntertwiningMap «μ»
          ((pointRepresentation X.coaction).comp κ)) = 1 :=
        (restrictionHomEquiv κ hsep δ.action X.coaction).finrank_eq.symm.trans
          (hChamberLowestMultiplicity t.val a)
      exact hFormFromPairing (L := g₀) κ hsep «μ» pμ hpμ hposμ hiμ X Yopp (J t.val)
        hmX (hJ t.val).1 (hPointOccurs t) (hKSduality t.val a) (hPositiveImage t)
    have hPointwise (t : Ray) :
        ∃ H : (J t.val).V →ₗ⋆[ℂ] (J t.val).V →ₗ[ℂ] ℂ,
          H.IsSymm ∧ H.SeparatingLeft ∧
          (∀ k z z', H («γ» t.val k z) («γ» t.val k z') = H z z') ∧
          (∀ C z z', H (lift ℂ (J t.val).action C z) z' =
            H z (lift ℂ (J t.val).action (complexEnvelopingAdjoint g₀ C) z')) ∧
          ∀ u w : isotypic «μ» ρ,
            H (q t ⟨u.val, hU t u⟩) (q t ⟨w.val, hU t w⟩) = B u.val w.val := by
      letI : IsSemisimpleRepresentation («γ» t.val) :=
        hCompactSemisimple (J t.val).coaction
      exact hNormalizedImage (K := K[n + 1 + m] × K[n + 1]) (L := g₀) (D := Fin δ.dim → ℂ)
        (V := (T 0).V) (W := (J t.val).V) «μ» ρ («γ» t.val) (J t.val).action
        hMultiplicity B hBsymm hBpositive hBinvariant (N t) (q t) (hSurjective t)
        (hU t) (hPointOccurs t) (hHermitian t)
    have hForms := Classical.skolem.mp hPointwise
    have hRemainingDetectingInjective (t : Ray) :
        letI := τ.action
        letI := (chamberFamily t.val leviOpposite).coaction
        letI := (chamberFamily t.val (quaternionicOppositeChamber (n + 1) positiveChamber)).coaction
        Function.Injective (RationalComodule.postcompose (U := Fin τ.dim → ℂ)
          (GKModule.toComoduleHom (GKModule.morphism_intertwines
            (KS.operator t.val leviOpposite (quaternionicOppositeChamber (n + 1) positiveChamber)
              (hPositiveBackward t _))))) :=
      hChamber n m lam hlam F hs δ hδ σ hAdmissible
        hDetectingShiftCases τ hτweight KS hKScomposition hKSforward hKSlocality
        positiveChamber leviOpposite hPositiveBackward hLeviRemainingActive
        hChamberEvaluationInjective hChamberLowestMultiplicity hRootLowestNonzero t
    have hSelectedDimensionFormula (t : Ray) :
        FiniteDimensional ℂ (isotypic ν («γ» t.val)) ∧
        Module.finrank ℂ (isotypic ν («γ» t.val)) =
          Module.finrank ℂ (selectedNeutralMultiplicity τ v₀).range *
            Module.finrank ℂ (Fin τ.dim → ℂ) := by
      let V := (rayOuter t).obj (rayTempered t selectedIndex)
      letI : IsSemisimpleRepresentation ((pointRepresentation V.coaction).comp κ) :=
        hCompactSemisimple V.coaction
      have hLong : selectedLong t = selectedNeutral t ≫
          KS.operator t.val leviOpposite (quaternionicOppositeChamber (n + 1) positiveChamber)
            (hPositiveBackward t _) := by
        exact (congrArg (fun f : chamberFamily t.val positiveChamber ⟶
              chamberFamily t.val (quaternionicOppositeChamber (n + 1) positiveChamber) ↦
            rayStandardInclusion t selectedIndex ≫ f) (hLeviComplementFactorization t)).trans
          (Category.assoc (rayStandardInclusion t selectedIndex)
            (KS.operator t.val positiveChamber leviOpposite (hPositiveForward t _))
            (KS.operator t.val leviOpposite (quaternionicOppositeChamber (n + 1) positiveChamber)
              (hPositiveBackward t _))).symm
      have hdim := compactImageDimension κ hsep τ.action V _ _ (J t.val)
        (selectedLong t) (selectedNeutral t)
        (KS.operator t.val leviOpposite (quaternionicOppositeChamber (n + 1) positiveChamber)
          (hPositiveBackward t _)) hLong (Classical.choice (hSelectedLongImageIso t))
        (hRemainingDetectingInjective t) ((hJ t.val).2.1 τ.dim τ.action τ.simple)
      exact ⟨hdim.1, hdim.2.trans (congrArg (fun n : ℕ ↦ n * Module.finrank ℂ (Fin τ.dim → ℂ))
        (hSelectedNeutralRankConstant τ t))⟩
    refine hForms.elim fun H hH ↦ ?_
    refine ⟨{
      action := fun t ↦ π t.val
      transport := fun t ↦ E t.val
      transport_compact := fun t ↦ hE t.val
      transport_action := fun t ↦ hπ t.val
      affine := fun t ↦ hAffine t.val
      source_semisimple := inferInstance
      lowest_irreducible := inferInstance
      detecting_irreducible := inferInstance
      detecting_finite := by
        letI := τ.action
        letI := (T 0).coaction
        letI : Module.Finite ℂ (TauCeti.Comodule.Hom ℂ globalCoordinates
            (Fin τ.dim → ℂ) (T 0).V) :=
          quaternionicResidualOrdinaryStandardModule_compactHom_finite
            (n + 1) m lam (F.exponentsAt 0) τ.action
        exact Module.Finite.equiv (restrictionHomEquiv κ hsep τ.action (T 0).coaction)
      lowest_multiplicity := hMultiplicity
      reference := B
      reference_symmetric := hBsymm
      reference_positive := hBpositive
      reference_invariant := hBinvariant
      direction_symmetric := hDirection
      lowest_form := pμ
      lowest_form_symmetric := hpμ
      lowest_form_positive := hposμ
      lowest_form_invariant := hiμ
      detecting_form := pν
      detecting_form_symmetric := hpν
      detecting_form_positive := hposν
      detecting_form_invariant := hiν
      selected := fun t ↦ J t.val
      selected_irreducible := fun t ↦ (hJ t.val).1
      selected_admissible := fun t ↦ (hJ t.val).2.1
      selected_subquotient := fun t ↦ (hJ t.val).2.2.1
      selected_lowest := fun t ↦ (hJ t.val).2.2.2.1
      selected_unique := fun t ↦ (hJ t.val).2.2.2.2.1
      selected_semisimple := fun t ↦ hCompactSemisimple (J t.val).coaction
      selected_simple := fun t ↦ SectionThree.isSimpleModule_of_irreducible_pair
        (J t.val) κ hsep (hJ t.val).1
      selected_covariance := fun t k X z ↦
        GKModule.atPoint_action (J t.val) (κ k).ofConv X z
      domain := N
      quotient := q
      quotient_surjective := hSurjective
      lowest_occurs := hPointOccurs
      domain_contains_lowest := hU
      domain_stable := hN
      quotient_action := hQuotient
      form := H
      form_symmetric := fun t ↦ (hH t).1
      form_separating := fun t ↦ (hH t).2.1
      form_invariant := fun t ↦ (hH t).2.2.1
      form_adjoint := fun t ↦ (hH t).2.2.2.1
      normalized_lowest := fun t ↦ (hH t).2.2.2.2
      dimension := Module.finrank ℂ (selectedNeutralMultiplicity τ v₀).range *
        Module.finrank ℂ (Fin τ.dim → ℂ)
      dimension_constant := hSelectedDimensionFormula
      real_direction := Y
      lowest_vector := u
      detecting_vector := detectingVector
      detects := hDetects }⟩
    · intro u
      have hi : rayStandardInclusion u selectedIndex =
          (rayOuter u).map ((rayTemperedBicone u).ι selectedIndex ≫ (rayTemperedIso u).inv) ≫
            (rayStages u).inv :=
        ((rayOuter u).map_comp_assoc ((rayTemperedBicone u).ι selectedIndex)
          (rayTemperedIso u).inv (rayStages u).inv).symm
      let L := KS.operator u.val positiveChamber (quaternionicOppositeChamber (n + 1) positiveChamber)
        (hPositiveForward u _)
      have hf : selectedLong u =
          (rayOuter u).map ((rayTemperedBicone u).ι selectedIndex ≫ (rayTemperedIso u).inv) ≫
            (rayStages u).inv ≫ L :=
        (congrArg (fun i ↦ i ≫ L) hi).trans (Category.assoc _ _ L)
      have hpos := @hRayPositive u temperedSize (rayTempered u)
        (rayTemperedBicone u) (hRayTemperedBilimit u) (hRayTemperedIrreducible u)
        (rayTemperedIso u) selectedIndex
      exact Eq.mpr (congrArg (fun f : (rayOuter u).obj (rayTempered u selectedIndex) ⟶
          chamberFamily u.val (quaternionicOppositeChamber (n + 1) positiveChamber) ↦
        SectionThree.PositiveLanglandsImage (originalQuaternionicCompactWeightData (n + 1 + m) (n + 1)) f) hf) hpos
    · intro V _ _ u c
      exact stagedEvaluation_colinear (Q := coarsePair 0)
        (S := chamberFamily u.val positiveChamber)
        (quaternionicResidualOrdinaryNormalizedData (n + 1) m (cAt u.val))
        (originalQuaternionicSymplecticCartanPair (n + 1 + m) (n + 1)).preservesBracket
        (rayCharacter u) (rayZeroInduction u)
        (congrArg (fun x : GroupLike ℂ (coarseCoordinates u.val) ↦
          (x : coarseCoordinates u.val)) (hRayCharacterValue u))
        (coarseCoordinateMap u) (coarseLeviEquiv u).symm.toLieHom
        (hCoarseInverseTangent u) (hCoarseInverseAdjoint u)
        (rayZeroInduction v₀) (rayZeroIso u) (rayStages u) (globalToCoarse v₀)
        ((congrArg (coarseCoordinateMap u).comp
          (quaternionicResidualOrdinaryNormalizedData_compact_coordinate (n + 1) m (cAt u.val))).trans
            (hCoarseCoordinateSquare u)) c
    · intro u
      have ht : (rayEvaluation v₀).comp (rayZeroLinear u) = rayEvaluation u := by
        exact quaternionicCoarseZeroTransport_evaluation (n + 1) m (cAt u.val) (cAt 0)
          (rayStage u) (rayStage v₀) (coarseCoordinateMap u) (coarseLeviEquiv u)
          (hCoarseInverseTangent u) (hCoarseInverseAdjoint u)
          (quaternionicChamberDegrees positiveChamber lam) (rayZeroTransport u)
      let outer := (rayOuterEvaluation u).comp (GKModule.linearMap (rayStages u).hom)
      have hR := congrArg (fun t : (rayZeroInduction u).V →ₗ[ℂ] rayCoefficient.V ↦ t.comp outer) ht
      have hPartial : (rayEvaluation v₀).comp (rayPartialEvaluation u) =
          (rayEvaluation u).comp outer :=
        (LinearMap.comp_assoc outer (rayZeroLinear u) (rayEvaluation v₀)).symm.trans hR
      have hF := congrArg (fun t : (chamberFamily u.val positiveChamber).V →ₗ[ℂ] rayCoefficient.V ↦
        (quaternionicChamberFibreCoordinates (n + 1) m lam positiveChamber).toLinearMap.comp t) hPartial
      exact hF.trans (hRayStagesEvaluation u)
  exact ⟨σ, τ, hChoice.1, hτweight, hτneighbor, hSelected⟩

end ClassicalFPP.SectionFive
