import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.QuaternionicLongSummand
import AlgebraicFPP.Symplectic.ProjectedFrameLowest
import AlgebraicFPP.Symplectic.QuaternionicChamberLowest
import AlgebraicFPP.Symplectic.QuaternionicRayOpposite
import AlgebraicFPP.Symplectic.QuaternionicRayCompactIso
import AlgebraicFPP.Symplectic.QuaternionicRayIdentification
import AlgebraicFPP.Symplectic.CoordinateRestrictionPresentation
import AlgebraicFPP.Symplectic.NeutralRank
import AlgebraicFPP.Symplectic.LowestFactor
import AlgebraicFPP.Symplectic.ProjectedMultiplicity
import AlgebraicFPP.Symplectic.InducedProjector
import AlgebraicFPP.Symplectic.ImageThrough
import AlgebraicFPP.Symplectic.QuaternionicChamberCompact
import AlgebraicFPP.Symplectic.QuaternionicInnerZero
import AlgebraicFPP.Symplectic.NonzeroProjector
import ClassicalFPP.SectionFiveQuaternionicPositiveSummands
import ClassicalFPP.SectionFiveQuaternionicEvaluationProjectors
import ClassicalFPP.SectionFiveQuaternionicZeroStageEvaluation
import ClassicalFPP.SectionFiveQuaternionicStagedEvaluationMaps
import ClassicalFPP.SectionFiveQuaternionicZeroStageTransport
import ClassicalFPP.SectionFiveQuaternionicCoordinateTransportLinear
import ClassicalFPP.SectionFiveQuaternionicCoordinateComparison
import ClassicalFPP.SectionFiveQuaternionicPositiveStages
import ClassicalFPP.SectionFiveQuaternionicFamilyTransport
import ClassicalFPP.SectionFiveQuaternionicProposition52
import ClassicalFPP.SectionFiveQuaternionicKnappSteinInput
import AlgebraicFPP.Symplectic.QuaternionicSelectedLong
import AlgebraicFPP.Symplectic.QuaternionicChamberCriterion
import AlgebraicFPP.Symplectic.QuaternionicPair
import ClassicalFPP.CompactMultiplicityOneSubquotients
import ClassicalFPP.SectionFiveQuaternionicEvaluationDetermines
import ClassicalFPP.SectionFiveQuaternionicDeformationCompactPicture
import ClassicalFPP.SectionFiveQuaternionicPointSeparation
import ClassicalFPP.SectionFiveQuaternionicOrdinaryFiniteMultiplicity

/-! Normalized long intertwiners at the moving parameters of Proposition 5.3. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct CategoryTheory.MonObj BigOperators Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1150000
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

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
private theorem component_nonzero_of_partial_projector
    {A g U W : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] {X Y : Representations.{0} P}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (π : X ⟶ Y) (i : Y ⟶ X) (j : U →ₗ[ℂ] X.V)
    (ε : X.V →ₗ[ℂ] W) (r : Module.End ℂ W)
    (h : ∀ z, ε (Representations.linearMap (π ≫ i) z) = r (ε z))
    (hne : r.comp (ε.comp j) ≠ 0) : (Representations.linearMap π).comp j ≠ 0 := by
  intro hz
  apply hne
  refine LinearMap.ext fun v ↦ ?_
  have he : Representations.linearMap π (j v) = 0 := LinearMap.congr_fun hz v
  have he' : Representations.linearMap (π ≫ i) (j v) = 0 :=
    (congrArg (Representations.linearMap i) he).trans (map_zero _)
  exact (h (j v)).symm.trans ((congrArg ε he').trans (map_zero ε))

/-- Separation by total evaluation implies that partial evaluation
is nonzero on every nonzero compact embedding. -/
private theorem chamber_partial_nonzero
    {A U V W D E : Type} [CommRing A] [HopfAlgebra ℂ A]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup D] [Module ℂ D]
    [AddCommMonoid E] [Module ℂ E]
    [TauCeti.Comodule ℂ A U] [TauCeti.Comodule ℂ A V]
    (j : TauCeti.Comodule.Hom ℂ A U V) (hj : j.toLinearMap ≠ 0)
    (p : V →ₗ[ℂ] W) (a : W →ₗ[ℂ] D) (b : D →ₗ[ℂ] E) (e : V →ₗ[ℂ] E)
    (hb : b.comp (a.comp p) = e)
    (he : ∀ f g : TauCeti.Comodule.Hom ℂ A U V,
      (∀ u, e (f u) = e (g u)) → f = g) :
    p.comp j.toLinearMap ≠ 0 := by
  intro h
  apply hj
  refine congrArg (fun m : TauCeti.Comodule.Hom ℂ A U V ↦ m.toLinearMap) (he j 0 fun u ↦ ?_)
  have hpu : p (j u) = 0 := LinearMap.congr_fun h u
  rw [← hb]
  change b (a (p (j u))) = b (a (p 0))
  exact congrArg (fun x ↦ b (a x)) (hpu.trans (map_zero p).symm)

private theorem evaluation_after_transport {U V W L D : Type}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup L] [Module ℂ L]
    [AddCommMonoid D] [Module ℂ D]
    (b : W →ₗ[ℂ] L) (p : V →ₗ[ℂ] W) (a : V →ₗ[ℂ] L) (e : U →ₗ[ℂ] V)
    (f : L →ₗ[ℂ] D) (q : U →ₗ[ℂ] D)
    (hp : b.comp p = a) (hq : f.comp (a.comp e) = q) :
    f.comp (b.comp (p.comp e)) = q := by
  subst a
  exact hq

set_option Elab.async false in
set_option maxHeartbeats 3300000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem quaternionicSelectedLong_succ
    (hQuaternionicKS : QuaternionicStandardIntertwinersStatement.{0})
    (hChamber : QuaternionicChamberCriterion)
    (n m : ℕ) (lam : Weight (n + 1)) (hlam : Antitone lam)
    (F : QuaternionicDeformationParameters (n + 1) m lam) (hs : 0 < (n + 1))
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra ((n + 1) + m) (n + 1)))
    (hδ : (originalQuaternionicCompactWeightData ((n + 1) + m) (n + 1)).IsHighestWeight δ
      (originalQuaternionicRowWeight ((n + 1) + m) (n + 1) (0 : Weight ((n + 1) + m)) lam))
    (hlowest : ∀ x : Fin (n + 1) → ℝ,
      letI := δ.action
      let S := quaternionicResidualOrdinaryStandardModule (n + 1) m lam x
      letI := S.coaction
      (originalQuaternionicCompactWeightData ((n + 1) + m) (n + 1)).IsLowest S.coaction δ ∧
        Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ]
          quaternionicCompactProductCoordinateAlgebra ((n + 1) + m) (n + 1))
          (Fin δ.dim → ℂ) S.V) = 1)
    (σ : Fin (n + 1) ⊕ Fin (n + 1))
    (hAdmissible : Antitone (minusculeShift lam σ) ∧ ∀ i, 0 ≤ minusculeShift lam σ i)
    (hDetectingShiftCases : (minusculeShiftDegree σ = -1 ∧ ∃ i ∈ F.moving, lam i = 1) ∨
      (minusculeShiftDegree σ = 1 ∧ ∀ i ∈ F.moving, lam i = 0))
    (τ : CompactType (quaternionicCompactProductCoordinateAlgebra ((n + 1) + m) (n + 1)))
    (hτweight : (originalQuaternionicCompactWeightData ((n + 1) + m) (n + 1)).IsHighestWeight τ
      (originalQuaternionicCompactWeightEquiv ((n + 1) + m) (n + 1)
        (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin ((n + 1) + m))),
          minusculeRowWeight (fun j ↦ (lam j : ℂ)) + minusculeSignedWeight σ))) :
    Nonempty (QuaternionicSelectedLong (n + 1) m lam F δ τ) := by
  classical
  let g₀ := quaternionicSymplecticRealLie (signaturePlaneSign (Fin (n + 1 + m)) (Fin (n + 1)))
  let g := ℂ ⊗[ℝ] g₀
  have hred := quaternionicCompact_isLinearlyReductive (n + 1 + m) (n + 1)
  refine (hQuaternionicKS (n + 1) m lam F.exponentsAt).elim fun KS hKS ↦ ?_
  have hKSforward := hKS.1
  have hKSfixed := hKS.2.1
  have hKSpositive := hKS.2.2.1
  have hKSlocality := hKS.2.2.2
  let chamberFamily := quaternionicChamberStandardFamily (n + 1) m lam F.exponentsAt
  proof_checkpoint "construction: have hOnceAt"
  have hOnceAt (v : ℝ) (a : QuaternionicOrdinaryChamber (n+1)) :
      LowestOnce (n+1) m δ (chamberFamily v a) :=
    chamber_lowest_once (n+1) m lam (F.exponentsAt v) hQuaternionicKS δ
      (hlowest (F.exponentsAt v)) a
  have hLowestInChamber (v : ℝ) (a : QuaternionicOrdinaryChamber (n+1)) :=
    (hOnceAt v a).1
  proof_checkpoint "construction: refine F.exists_ordering_chamber"
  refine F.exists_ordering_chamber.elim fun positiveChamber hPC ↦ ?_
  checked_auxiliary =>
    have hPositiveSigns := hPC.1
    have hPositiveChamber := hPC.2
    have hPositiveRootOrdered := F.positive_root_order positiveChamber hPositiveSigns hPositiveChamber
    have hOppositeGrading (a : QuaternionicOrdinaryChamber (n + 1)) :
        quaternionicChamberGrading (quaternionicOppositeChamber (n + 1) a) =
          -quaternionicChamberGrading a := by
      funext i
      simp [quaternionicOppositeChamber, quaternionicChamberGrading,
        Units.val_neg, Int.cast_neg, neg_mul]
    have hPositiveForward (t : Ray) (b : QuaternionicOrdinaryChamber (n + 1)) :
        KS.regular t.val positiveChamber b :=
      hKSforward t.val positiveChamber b (fun i j hij _ ↦ hPositiveRootOrdered t i j hij)
    proof_checkpoint "construction: have hPositiveBackward"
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
    proof_checkpoint "construction: refine (F.exists_moving_opposite"
    refine (F.exists_moving_opposite positiveChamber hPositiveSigns hPositiveChamber).elim fun leviOpposite hLC ↦ ?_
    checked_auxiliary =>
      have hLeviRemainingActive := hLC.1
      have hLeviComplementCentral := hLC.2
      let cAt (v : ℝ) := quaternionicChamberExponents positiveChamber (F.exponentsAt v)
      have hCoarseRayBlocks := F.constant_blocks positiveChamber hPositiveSigns
      have hCoarseLeviEqual (u : Ray) :=
        QuaternionicRay.levi_eq (n + 1) m (cAt u.val) (cAt 0) (hCoarseRayBlocks u)
      proof_checkpoint "construction: have hCoarseCompactComparison"
      have hCoarseCompactComparison (u : Ray) :=
        QuaternionicRay.compact_comparison (n + 1) m (cAt u.val) (cAt 0) (hCoarseRayBlocks u)
      let H (d : Fin (n + 1) → ℝ) : g :=
        (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement (n + 1) m d
      proof_checkpoint "construction: choose coarseCompactIso"
      choose coarseCompactIso hCoarseCompactSquare using hCoarseCompactComparison
      checked_auxiliary =>
        let globalCoordinates := ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1)
        let coarseCoordinates (v : ℝ) := quaternionicResidualOrdinaryCompactCoordinates (n + 1) m (cAt v)
        letI coarseRing (v : ℝ) : CommRing (coarseCoordinates v) := inferInstance
        letI coarseAlgebra (v : ℝ) : Algebra ℂ (coarseCoordinates v) := inferInstance
        letI coarseModule (v : ℝ) : Module ℂ (coarseCoordinates v) := Algebra.toModule
        letI coarseHopf (v : ℝ) : HopfAlgebra ℂ (coarseCoordinates v) := inferInstance
        let coarseLevi (v : ℝ) := quaternionicResidualOrdinaryLevi (n + 1) m (cAt v)
        let coarsePair (v : ℝ) := quaternionicResidualOrdinaryLeviPair (n + 1) m (cAt v)
        letI coarsePresentation (v : ℝ) : (coarsePair v).Presentation :=
          quaternionicResidualOrdinaryLeviPresentation (n + 1) m (cAt v)
        let coarseCoordinateMap (u : Ray) :=
          (coarseCompactIso u).hom.hom
        let coarseCoordinateInverse (u : Ray) :=
          (coarseCompactIso u).inv.hom
        have hIdentifications (u : Ray) := QuaternionicRay.exists_pair_identification (n + 1) m
          (cAt u.val) (cAt 0) (coarseCompactIso u) (hCoarseCompactSquare u) (hCoarseLeviEqual u)
        choose coarseLeviEquiv hIncl hPairSquare using hIdentifications
        checked_auxiliary =>
          have hSquare (u : Ray) := (hPairSquare u).1
          have hCoarseCoordinateSquare (u : Ray) := (hSquare u).1
          have hCoarseCoordinateInverseComp (u : Ray) := (hSquare u).2.2.1
          have hCoarseCoordinateCompInverse (u : Ray) := (hSquare u).2.2.2
          checked_auxiliary =>
            have hForward (u : Ray) := (hPairSquare u).2.1
            have hBackward (u : Ray) := (hPairSquare u).2.2
            checked_auxiliary =>
              have hCoarseInverseTangent (u : Ray) := (hForward u).1
              have hCoarseInverseAdjoint (u : Ray) := (hForward u).2
              have hCoarseReverseTangent (u : Ray) := (hBackward u).1
              have hCoarseReverseAdjoint (u : Ray) := (hBackward u).2
              checked_auxiliary =>
                proof_checkpoint "construction: letI coarseForwardPresentation"
                letI coarseForwardPresentation (u : Ray) :
                    (SectionFour.coordinateRestrictedPair (coarsePair u.val) (coarseCoordinateMap u)).Presentation :=
                  SectionFour.coordinateRestrictionPresentation (coarsePair u.val)
                    (coarseCoordinateMap u) (coarseCoordinateInverse u)
                    (hCoarseCoordinateInverseComp u) (hCoarseCoordinateCompInverse u)
                letI coarseBackwardPresentation (u : Ray) :
                    (SectionFour.coordinateRestrictedPair (coarsePair 0) (coarseCoordinateInverse u)).Presentation :=
                  SectionFour.coordinateRestrictionPresentation (coarsePair 0)
                    (coarseCoordinateInverse u) (coarseCoordinateMap u)
                    (hCoarseCoordinateCompInverse u) (hCoarseCoordinateInverseComp u)
                proof_checkpoint "construction: let coarseModuleInverse"
                let coarseModuleInverse (u : Ray) : Representations.{0} (coarsePair 0) ⥤ Representations.{0} (coarsePair u.val) :=
                  Representations.restrictCompactFunctor
                      (SectionFour.coordinatePairRestriction (coarsePair 0) (coarseCoordinateInverse u)) ⋙
                    Representations.restrictLieFunctor (coarseLeviEquiv u).toLieHom
                      (hCoarseReverseTangent u) (hCoarseReverseAdjoint u)
                let hCoarseRoundtrip (u : Ray) :=
                  inverseCoordinateRestrictionIso (coarsePair u.val) (coarsePair 0)
                    (coarseCoordinateMap u) (coarseCoordinateInverse u)
                    (coarseLeviEquiv u).symm.toLieHom (coarseLeviEquiv u).toLieHom
                    (hCoarseInverseTangent u) (hCoarseInverseAdjoint u)
                    (hCoarseReverseTangent u) (hCoarseReverseAdjoint u)
                    (hCoarseCoordinateInverseComp u) (coarseLeviEquiv u).symm_apply_apply
                checked_auxiliary =>
                  proof_checkpoint "construction: have hPositiveStages"
                  have hPositiveStages (t : Ray) :=
                    quaternionicChamber_positive_induction_in_stages n m lam F.exponentsAt t.val
                      positiveChamber (hPositiveChamber t)
                  proof_checkpoint "construction: have hPositiveSummands"
                  have hPositiveSummands (t : Ray) :=
                    quaternionicChamber_positive_summands (n + 1) m lam F.exponentsAt t.val positiveChamber KS
                      hKSpositive (hPositiveChamber t)
                      (hPositiveForward t (quaternionicOppositeChamber (n + 1) positiveChamber)) (hPositiveStages t)
                  checked_auxiliary =>
                    proof_checkpoint "construction: choose rayStage"
                    choose rayStage rayCharacter hRayCharacterValue rayStages hRayStagesEvaluation
                      hRayRelativeSpan hRayPositive using hPositiveSummands
                    checked_auxiliary =>
                      let rayZeroInduction (u : Ray) : Representations.{0} (coarsePair u.val) :=
                        quaternionicCoarseZeroInduction (n + 1) m (cAt u.val) (rayStage u)
                          (quaternionicChamberDegrees positiveChamber lam)
                      let rayCoefficient := quaternionicResidualOrdinaryNormalizedCoefficient (n + 1) m
                        (quaternionicChamberDegrees positiveChamber lam) 0
                      let rayEvaluation (u : Ray) : (rayZeroInduction u).V →ₗ[ℂ] rayCoefficient.V :=
                        (rayStage u).inner.parameterEvaluation (rayStage u).coarse_bracket
                          (rayStage u).zeroCharacter rayCoefficient
                      proof_checkpoint "construction: let rayZeroTransport"
                      let rayZeroTransport (u : Ray) :=
                        quaternionicCoarseZeroTransport (n + 1) m (cAt u.val) (cAt 0) (rayStage u) (rayStage v₀)
                          (coarseCoordinateMap u) (coarseCoordinateInverse u) (coarseLeviEquiv u)
                          (hCoarseInverseTangent u) (hCoarseInverseAdjoint u)
                          (hCoarseReverseTangent u) (hCoarseReverseAdjoint u)
                          (hCoarseCoordinateInverseComp u) (hCoarseCoordinateCompInverse u)
                          (hIncl u) (hCoarseCoordinateSquare u)
                          (quaternionicChamberDegrees positiveChamber lam)
                      let rayZeroIso (u : Ray) := (rayZeroTransport u).iso
                      proof_checkpoint "construction: let rayZeroLinear"
                      let rayZeroLinear (u : Ray) :=
                        coordinateTransportLinear (coarsePair u.val) (coarsePair 0)
                          (coarseCoordinateMap u) (coarseLeviEquiv u).symm.toLieHom
                          (hCoarseInverseTangent u) (hCoarseInverseAdjoint u)
                          (rayZeroInduction u) (rayZeroInduction v₀) (rayZeroIso u)
                      proof_checkpoint "construction: let rayToFixedZero"
                      let rayToFixedZero (u : Ray) :
                          rayZeroInduction u ≅ (coarseModuleInverse u).obj (rayZeroInduction v₀) :=
                        (hCoarseRoundtrip u (rayZeroInduction u)).symm ≪≫
                          (coarseModuleInverse u).mapIso (rayZeroIso u)
                      proof_checkpoint "construction: have hCoarseInverseIrreducible"
                      have hCoarseInverseIrreducible (u : Ray) (X : Representations.{0} (coarsePair 0))
                          (hX : X.IsIrreducible) : ((coarseModuleInverse u).obj X).IsIrreducible := by
                        exact coordinateRestriction_irreducible (coarsePair 0) (coarsePair u.val)
                          (coarseCoordinateInverse u) (coarseLeviEquiv u).toLieHom
                          (hCoarseReverseTangent u) (hCoarseReverseAdjoint u)
                          (Function.LeftInverse.injective
                            (show Function.LeftInverse (coarseCoordinateMap u) (coarseCoordinateInverse u) from
                              fun z ↦ DFunLike.congr_fun (hCoarseCoordinateCompInverse u) z))
                          (coarseLeviEquiv u).surjective X hX
                      proof_checkpoint "construction: let rayOuter ("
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
                      proof_checkpoint "construction: let rayPartialEvaluation"
                      let rayPartialEvaluation (u : Ray) :
                          (chamberFamily u.val positiveChamber).V →ₗ[ℂ] (rayZeroInduction v₀).V :=
                        (rayZeroLinear u).comp
                          ((rayOuterEvaluation u).comp (Representations.linearMap (rayStages u).hom))
                      have hRayPartialColinear : ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
                          (u : Ray) (c : TauCeti.Comodule ℂ globalCoordinates V),
                          letI := c
                          letI := (chamberFamily u.val positiveChamber).coaction
                          ∀ f : TauCeti.Comodule.Hom ℂ globalCoordinates V (chamberFamily u.val positiveChamber).V,
                            (TensorProduct.map ((rayPartialEvaluation u).comp f.toLinearMap) LinearMap.id).comp
                              (corestrictRationalComodule (globalToCoarse v₀).toCoalgHom c).coact =
                            (rayZeroInduction v₀).coaction.coact.comp ((rayPartialEvaluation u).comp f.toLinearMap) := by
                        checked_auxiliary =>
                          intro V _ _ u c
                          proof_checkpoint "construction: coefficient on stages"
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
                      have hRayCompositeEvaluation : ∀ u : Ray,
                          (quaternionicNormalizedChamberFibre (n + 1) m lam positiveChamber).comp
                              ((rayEvaluation v₀).comp (rayPartialEvaluation u)) =
                            quaternionicFamilyEvaluation (n + 1) m lam F.exponentsAt u.val positiveChamber := by
                        checked_auxiliary =>
                          intro u
                          have ht : (rayEvaluation v₀).comp (rayZeroLinear u) = rayEvaluation u := by
                            exact quaternionicCoarseZeroTransport_evaluation (n + 1) m (cAt u.val) (cAt 0)
                              (rayStage u) (rayStage v₀) (coarseCoordinateMap u) (coarseLeviEquiv u)
                              (hCoarseInverseTangent u) (hCoarseInverseAdjoint u)
                              (quaternionicChamberDegrees positiveChamber lam) (rayZeroTransport u)
                          let outer := (rayOuterEvaluation u).comp (Representations.linearMap (rayStages u).hom)
                          proof_checkpoint "construction: moving evaluation"
                          refine evaluation_after_transport (rayEvaluation v₀) (rayZeroLinear u)
                            (rayEvaluation u) outer (quaternionicNormalizedChamberFibre (n+1) m lam positiveChamber)
                            (quaternionicFamilyEvaluation (n+1) m lam F.exponentsAt u.val positiveChamber) ht ?_
                          proof_checkpoint "construction: evaluation by stages"
                          exact hRayStagesEvaluation u
                      proof_checkpoint "construction: have hChamberEvaluationInjective"
                      have hChamberEvaluationInjective {V : Type} [AddCommGroup V] [Module ℂ V]
                          (u : Ray) (a : QuaternionicOrdinaryChamber (n + 1)) (c : TauCeti.Comodule ℂ globalCoordinates V) :
                          letI := c
                          letI := (chamberFamily u.val a).coaction
                          ∀ (f g : TauCeti.Comodule.Hom ℂ globalCoordinates V (chamberFamily u.val a).V),
                            (∀ z, quaternionicChamberEvaluation (n + 1) m lam (F.exponentsAt u.val) a (f z) =
                              quaternionicChamberEvaluation (n + 1) m lam (F.exponentsAt u.val) a (g z)) → f = g := by
                        exact quaternionicChamberEvaluation_determines (n + 1) m lam (F.exponentsAt u.val) a V c
                      letI := δ.action
                      letI := (chamberFamily 0 positiveChamber).coaction
                      refine (hLowestInChamber 0 positiveChamber).1.elim fun lowestEmbedding hLowestEmbedding ↦ ?_
                      let lowestPartial := (rayPartialEvaluation v₀).comp lowestEmbedding.toLinearMap
                      proof_checkpoint "construction: have hLowestPartial"
                      have hLowestPartial : lowestPartial ≠ 0 :=
                        chamber_partial_nonzero (A := globalCoordinates) (U := Fin δ.dim → ℂ)
                          (V := (chamberFamily 0 positiveChamber).V) (W := (rayZeroInduction v₀).V)
                          (D := rayCoefficient.V) (E := ⨂[ℂ] i : Fin (n + 1), Sym[ℂ]^(lam i) (ℂ × ℂ))
                          lowestEmbedding hLowestEmbedding (rayPartialEvaluation v₀) (rayEvaluation v₀)
                          (quaternionicChamberFibreCoordinates (n + 1) m lam positiveChamber).toLinearMap
                          (quaternionicChamberEvaluation (n + 1) m lam (F.exponentsAt 0) positiveChamber)
                          (hRayCompositeEvaluation v₀) (hChamberEvaluationInjective v₀ positiveChamber δ.action)
                      proof_checkpoint "construction: have hFixedTempered"
                      have hFixedTempered : (rayZeroInduction v₀).LocallyFiniteSum :=
                        quaternionic_coarse_zero_locally_finite (n + 1) m (cAt 0) (rayStage v₀)
                          (quaternionicChamberDegrees positiveChamber lam) (hRayRelativeSpan v₀)
                      checked_auxiliary =>
                        refine (hFixedTempered.nonzero_projector (V := Fin δ.dim → ℂ)
                          lowestPartial hLowestPartial).elim fun temperedSize hSize ↦ ?_
                        refine hSize.elim fun temperedTypes hTypes ↦ ?_
                        refine hTypes.elim fun temperedBicone hBicone ↦ ?_
                        refine hBicone.elim fun temperedIso hIso ↦ ?_
                        have hTemperedIrreducible := hIso.1
                        refine hIso.2.elim fun selectedIndex hSelectedPartial ↦ ?_
                        checked_auxiliary =>
                          proof_checkpoint "construction: let rayTempered ("
                          let rayTempered (u : Ray) (i : Fin temperedSize) := (coarseModuleInverse u).obj (temperedTypes i)
                          have hRayTemperedIrreducible (u : Ray) (i : Fin temperedSize) : (rayTempered u i).IsIrreducible :=
                            hCoarseInverseIrreducible u (temperedTypes i) (hTemperedIrreducible i)
                          let temperedComparison : rayZeroInduction v₀ ≅ temperedBicone.pt := temperedIso
                          let rayTemperedIso (u : Ray) :=
                            (rayToFixedZero u).trans ((coarseModuleInverse u).mapIso temperedComparison)
                          let fixedTemperedProjector (i : Fin temperedSize) : rayZeroInduction v₀ ⟶ rayZeroInduction v₀ :=
                            temperedIso.hom ≫ temperedBicone.π i ≫ temperedBicone.ι i ≫ temperedIso.inv
                          let coarseIn (u : Ray) (i : Fin temperedSize) : rayTempered u i ⟶ rayZeroInduction u :=
                            (coarseModuleInverse u).map (temperedBicone.ι i) ≫ (rayTemperedIso u).inv
                          let coarseOut (u : Ray) (i : Fin temperedSize) : rayZeroInduction u ⟶ rayTempered u i :=
                            (rayTemperedIso u).hom ≫ (coarseModuleInverse u).map (temperedBicone.π i)
                          have hCoarseSplit (u : Ray) (i : Fin temperedSize) : coarseIn u i ≫ coarseOut u i = 𝟙 (rayTempered u i) :=
                            QuaternionicRay.induced_split (coarseModuleInverse u) (rayTemperedIso u)
                              (temperedBicone.ι i) (temperedBicone.π i) (bicone_ι_π_self temperedBicone i)
                          let rayCoarseProjector (u : Ray) (i : Fin temperedSize) : rayZeroInduction u ⟶ rayZeroInduction u :=
                            (rayTemperedIso u).hom ≫ (coarseModuleInverse u).map (temperedBicone.π i) ≫
                              (coarseModuleInverse u).map (temperedBicone.ι i) ≫ (rayTemperedIso u).inv
                          let rayStandardProjection (u : Ray) (i : Fin temperedSize) :
                              chamberFamily u.val positiveChamber ⟶ (rayOuter u).obj (rayTempered u i) :=
                            (rayStages u).hom ≫ (rayOuter u).map (coarseOut u i)
                          let rayStandardInclusion (u : Ray) (i : Fin temperedSize) :
                              (rayOuter u).obj (rayTempered u i) ⟶ chamberFamily u.val positiveChamber :=
                            (rayOuter u).map (coarseIn u i) ≫ (rayStages u).inv
                          let rayStandardProjector (u : Ray) (i : Fin temperedSize) :
                              chamberFamily u.val positiveChamber ⟶ chamberFamily u.val positiveChamber :=
                            rayStandardProjection u i ≫ rayStandardInclusion u i
                          have hRayStandardSplit (u : Ray) (i : Fin temperedSize) :
                              rayStandardInclusion u i ≫ rayStandardProjection u i =
                                𝟙 ((rayOuter u).obj (rayTempered u i)) :=
                            QuaternionicRay.induced_split (rayOuter u) (rayStages u)
                              (coarseIn u i) (coarseOut u i) (hCoarseSplit u i)
                          proof_checkpoint "construction: have hRayStandardProjectorFormula"
                          have hRayStandardProjectorFormula (u : Ray) (i : Fin temperedSize) :
                              rayStandardProjector u i = (rayStages u).hom ≫
                                (rayOuter u).map (rayCoarseProjector u i) ≫ (rayStages u).inv := by
                            exact QuaternionicRay.induced_projector (rayOuter u) (rayStages u) (rayTemperedIso u)
                              ((coarseModuleInverse u).map (temperedBicone.ι i)) ((coarseModuleInverse u).map (temperedBicone.π i))
                          have hRayCoarseProjectorIntertwines (u : Ray) (i : Fin temperedSize) (z : (rayZeroInduction u).V) :
                              rayZeroLinear u (Representations.linearMap (rayCoarseProjector u i) z) =
                                Representations.linearMap (fixedTemperedProjector i) (rayZeroLinear u z) := by
                            exact coordinateTransportLinear_projector (coarsePair u.val) (coarsePair 0)
                              (coarseCoordinateMap u) (coarseCoordinateInverse u)
                              (coarseLeviEquiv u).symm.toLieHom (coarseLeviEquiv u).toLieHom
                              (hCoarseInverseTangent u) (hCoarseInverseAdjoint u)
                              (hCoarseReverseTangent u) (hCoarseReverseAdjoint u)
                              (hCoarseCoordinateInverseComp u) (coarseLeviEquiv u).symm_apply_apply
                              (rayZeroInduction u) (rayZeroInduction v₀) (rayZeroIso u) temperedComparison
                              (temperedBicone.π i) (temperedBicone.ι i) z
                          proof_checkpoint "construction: have hRayPartialProjector"
                          have hRayPartialProjector (u : Ray) (i : Fin temperedSize) (z : (chamberFamily u.val positiveChamber).V) :
                              rayPartialEvaluation u (Representations.linearMap (rayStandardProjector u i) z) =
                                Representations.linearMap (fixedTemperedProjector i) (rayPartialEvaluation u z) := by
                            exact stagedEvaluation_projector (S := chamberFamily u.val positiveChamber)
                              (W := (rayZeroInduction v₀).V)
                              (quaternionicResidualOrdinaryNormalizedData (n + 1) m (cAt u.val))
                              (originalQuaternionicSymplecticCartanPair (n + 1 + m) (n + 1)).preservesBracket
                              (rayCharacter u) (rayZeroInduction u) (rayStages u)
                              (rayZeroLinear u) (rayCoarseProjector u i) (Representations.linearMap (fixedTemperedProjector i))
                              (hRayCoarseProjectorIntertwines u i)
                              (rayStandardProjector u i) (hRayStandardProjectorFormula u i) z
                          proof_checkpoint "construction: have hRayProjectorFrame"
                          have hRayProjectorFrame (u : Ray) (i : Fin temperedSize) :
                              letI := (chamberFamily 0 positiveChamber).coaction
                              letI := (chamberFamily u.val positiveChamber).coaction
                              ∀ j : TauCeti.Comodule.Hom ℂ globalCoordinates
                                  (chamberFamily 0 positiveChamber).V (chamberFamily u.val positiveChamber).V,
                                (∀ z, quaternionicChamberEvaluation (n + 1) m lam (F.exponentsAt u.val) positiveChamber (j z) =
                                  quaternionicChamberEvaluation (n + 1) m lam (F.exponentsAt 0) positiveChamber z) →
                                ∀ z, Representations.linearMap (rayStandardProjector u i) (j z) =
                                  j (Representations.linearMap (rayStandardProjector v₀ i) z) := by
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
                              Representations.linearMap (rayStandardProjection u i)
                                  (Representations.linearMap (rayStandardInclusion u i) z) = z :=
                            LinearMap.congr_fun (congrArg Representations.linearMap (hRayStandardSplit u i)) z
                          have hRayStandardInclusionInjective (u : Ray) (i : Fin temperedSize) :
                              Function.Injective (Representations.linearMap (rayStandardInclusion u i)) :=
                            Function.LeftInverse.injective (hRayStandardLeft u i)
                          proof_checkpoint "construction: have hFrames"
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
                          let zeroComponent (i : Fin temperedSize) :=
                            (Representations.linearMap (rayStandardProjection v₀ i)).comp lowestEmbedding.toLinearMap
                          proof_checkpoint "construction: have hSelectedComponentZero"
                          have hSelectedComponentZero : zeroComponent selectedIndex ≠ 0 :=
                            component_nonzero_of_partial_projector (U := Fin δ.dim → ℂ)
                              (W := (rayZeroInduction v₀).V)
                              (X := chamberFamily 0 positiveChamber) (Y := (rayOuter v₀).obj (rayTempered v₀ selectedIndex))
                              (rayStandardProjection v₀ selectedIndex) (rayStandardInclusion v₀ selectedIndex)
                              lowestEmbedding.toLinearMap (rayPartialEvaluation v₀)
                              (Representations.linearMap (fixedTemperedProjector selectedIndex))
                              (hRayPartialProjector v₀ selectedIndex) hSelectedPartial
                          proof_checkpoint "construction: have hSelectedLowest ("
                          have hSelectedLowest (u : Ray) :
                              (originalQuaternionicCompactWeightData (n + 1 + m) (n + 1)).IsLowest
                                ((rayOuter u).obj (rayTempered u selectedIndex)).coaction δ := by
                            refine (hFrames u.val positiveChamber).elim fun j hj ↦ ?_
                            exact lowest_of_projected_frame
                              (originalQuaternionicCompactWeightData (n + 1 + m) (n + 1)) δ
                              (X₀ := chamberFamily 0 positiveChamber) (X := chamberFamily u.val positiveChamber)
                              (V₀ := (rayOuter v₀).obj (rayTempered v₀ selectedIndex))
                              (V := (rayOuter u).obj (rayTempered u selectedIndex))
                              (rayStandardProjection v₀ selectedIndex) (rayStandardInclusion v₀ selectedIndex)
                              (rayStandardProjection u selectedIndex) (rayStandardInclusion u selectedIndex)
                              (hRayStandardInclusionInjective v₀ selectedIndex)
                              (hRayStandardInclusionInjective u selectedIndex)
                              lowestEmbedding hSelectedComponentZero j hj.1.1
                              (hRayProjectorFrame u selectedIndex j hj.2) (hLowestInChamber u.val positiveChamber)
                          let selectedZero : Ray := v₀
                          letI : ∀ (V W : Type) [AddCommGroup V] [Module ℂ V]
                              [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ globalCoordinates V]
                              [TauCeti.Comodule ℂ globalCoordinates W],
                              AddCommGroup (TauCeti.Comodule.Hom ℂ globalCoordinates V W) :=
                            fun _ _ _ _ _ _ _ _ ↦ Module.addCommMonoidToAddCommGroup ℂ
                          let selectedNeutral (u : Ray) :=
                            rayStandardInclusion u selectedIndex ≫
                              KS.operator u.val positiveChamber leviOpposite (hPositiveForward u leviOpposite)
                          let selectedNeutralMultiplicity
                              (σ : CompactType (quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1))) (u : Ray) :=
                            QuaternionicRay.onMultiplicity σ.action (selectedNeutral u)
                          proof_checkpoint "construction: have hSelectedNeutralRankConstant"
                          have hSelectedNeutralRankConstant
                              (σ : CompactType (quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1))) (u : Ray) :
                              Module.finrank ℂ (selectedNeutralMultiplicity σ u).range =
                                Module.finrank ℂ (selectedNeutralMultiplicity σ v₀).range := by
                            letI := σ.action
                            letI := (chamberFamily 0 positiveChamber).coaction
                            letI := (chamberFamily u.val positiveChamber).coaction
                            letI := (chamberFamily 0 leviOpposite).coaction
                            letI := (chamberFamily u.val leviOpposite).coaction
                            refine (hFrames u.val positiveChamber).elim fun j hvj ↦ ?_
                            refine (hFrames u.val leviOpposite).elim fun k hvk ↦ ?_
                            refine QuaternionicRay.projected_rank hred σ.action
                              (rayStandardInclusion selectedZero selectedIndex) (rayStandardProjection selectedZero selectedIndex)
                              (rayStandardInclusion u selectedIndex) (rayStandardProjection u selectedIndex)
                              (hRayStandardSplit selectedZero selectedIndex) (hRayStandardSplit u selectedIndex)
                              (KS.operator 0 positiveChamber leviOpposite (hPositiveForward selectedZero _))
                              (KS.operator u.val positiveChamber leviOpposite (hPositiveForward u _))
                              j k hvj.1 hvk.1 (hRayProjectorFrame u selectedIndex j hvj.2) ?_
                            intro z
                            refine hKSfixed 0 u.val positiveChamber leviOpposite
                              (hPositiveForward selectedZero _) (hPositiveForward u _) ?_ j k hvj.2 hvk.2 z
                            intro p q hpq hqp
                            have hζ : ζ p = ζ q := hLeviComplementCentral p q hpq hqp
                            have hp := (hParameter u.val p).trans (congrArg
                              (fun z : ℝ ↦ OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt 0) p + u.val * z) hζ)
                            exact ((congrArg₂ (fun x y : ℝ ↦ x - y) (hParameter u.val q) hp).trans
                              (add_sub_add_right_eq_sub _ _ _)).symm
                          have hChamberLowestMultiplicity (v : ℝ) (a : QuaternionicOrdinaryChamber (n+1)) :=
                            (hOnceAt v a).2
                          proof_checkpoint "construction: let selectedLong ("
                          let selectedLong (u : Ray) := rayStandardInclusion u selectedIndex ≫
                            KS.operator u.val positiveChamber (quaternionicOppositeChamber (n + 1) positiveChamber)
                              (hPositiveForward u _)
                          have hSelectedLongPositive : ∀ u : Ray, SectionThree.PositiveLanglandsImage
                              (originalQuaternionicCompactWeightData (n + 1 + m) (n + 1)) (selectedLong u) := by
                            checked_auxiliary =>
                              intro u
                              proof_checkpoint "construction: derive positive image"
                              let L := KS.operator u.val positiveChamber (quaternionicOppositeChamber (n + 1) positiveChamber)
                                (hPositiveForward u _)
                              have hf : selectedLong u =
                                  (rayOuter u).map (coarseIn u selectedIndex) ≫ (rayStages u).inv ≫ L :=
                                Category.assoc _ _ L
                              have hpos := hRayPositive u (coarseIn u selectedIndex)
                                (hRayTemperedIrreducible u selectedIndex)
                                ⟨coarseOut u selectedIndex, hCoarseSplit u selectedIndex⟩
                              exact Eq.mpr (congrArg (fun f : (rayOuter u).obj (rayTempered u selectedIndex) ⟶
                                  chamberFamily u.val (quaternionicOppositeChamber (n + 1) positiveChamber) ↦
                                SectionThree.PositiveLanglandsImage (originalQuaternionicCompactWeightData (n + 1 + m) (n + 1)) f) hf) hpos
                          proof_checkpoint "construction: exact quaternionicSelectedLong_of_summand"
                          have hinj := hChamber n m lam hlam F hs δ hδ σ hAdmissible hDetectingShiftCases τ hτweight
                            KS hKSforward hKSlocality positiveChamber leviOpposite hPositiveBackward hLeviRemainingActive
                            (@hChamberEvaluationInjective) hChamberLowestMultiplicity
                          proof_checkpoint "construction: apply abstract summand"
                          checked_auxiliary =>
                            have hsummand := quaternionicSelectedLong_of_summand (n + 1) m lam F δ τ KS positiveChamber
                              leviOpposite hPositiveBackward hChamberLowestMultiplicity hinj hPositiveForward
                            proof_checkpoint "construction: inserting chosen index"
                            have hind := hsummand (fun t ↦ (rayOuter t).obj (rayTempered t selectedIndex))
                              (fun t ↦ rayStandardInclusion t selectedIndex) (fun t ↦ rayStandardProjection t selectedIndex)
                              (fun t z ↦ ⟨Representations.linearMap (rayStandardInclusion t selectedIndex) z,
                                hRayStandardLeft t selectedIndex z⟩) hSelectedLowest
                            proof_checkpoint "construction: using the constant rank"
                            have hfinal := hind (hSelectedNeutralRankConstant τ)
                            proof_checkpoint "construction: using positivity"
                            exact hfinal hSelectedLongPositive

set_option maxHeartbeats 750000 in
/-- The summand detected at the base point persists along the ray. The chamber
criterion controls the last map and compact reciprocity controls the first. -/
theorem quaternionicSelectedLong_exists
    (hQuaternionicKS : QuaternionicStandardIntertwinersStatement.{0})
    (hChamber : QuaternionicChamberCriterion)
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
          (Fin δ.dim → ℂ) S.V) = 1)
    (σ : Fin s ⊕ Fin s)
    (hAdmissible : Antitone (minusculeShift lam σ) ∧ ∀ i, 0 ≤ minusculeShift lam σ i)
    (hDetectingShiftCases : (minusculeShiftDegree σ = -1 ∧ ∃ i ∈ F.moving, lam i = 1) ∨
      (minusculeShiftDegree σ = 1 ∧ ∀ i ∈ F.moving, lam i = 0))
    (τ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (hτweight : (originalQuaternionicCompactWeightData (s + m) s).IsHighestWeight τ
      (originalQuaternionicCompactWeightEquiv (s + m) s
        (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin (s + m))),
          minusculeRowWeight (fun j ↦ (lam j : ℂ)) + minusculeSignedWeight σ))) :
    Nonempty (QuaternionicSelectedLong s m lam F δ τ) := by
  cases s with
  | zero => exact False.elim ((Nat.lt_irrefl 0) hs)
  | succ n =>
    exact quaternionicSelectedLong_succ hQuaternionicKS hChamber n m lam hlam F hs δ hδ
      hlowest σ hAdmissible hDetectingShiftCases τ hτweight

end ClassicalFPP.SectionFive
