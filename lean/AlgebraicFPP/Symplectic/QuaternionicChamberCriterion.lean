import ClassicalFPP.SectionFiveExchangeSignedDegree
import ClassicalFPP.SectionFiveQuaternionicKnappSteinInput
import ClassicalFPP.SectionFiveQuaternionicDeformationParameters
import ClassicalFPP.SectionFiveQuaternionicProposition52

/-! Sufficient regularity and nonvanishing conditions for the remaining chamber change. -/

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

abbrev QuaternionicChamberCriterion : Prop :=
  ∀ n m : ℕ,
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
            (Representations.toComoduleHom (Representations.morphism_intertwines
              (KS.operator u.val a b h))).comp f ≠ 0),
      ∀ (t : Ray),
          letI := τ.action
          letI := (chamberFamily t.val leviOpposite).coaction
          letI := (chamberFamily t.val (quaternionicOppositeChamber s positiveChamber)).coaction
          Function.Injective (RationalComodule.postcompose (U := Fin τ.dim → ℂ)
            (Representations.toComoduleHom (Representations.morphism_intertwines
              (KS.operator t.val leviOpposite (quaternionicOppositeChamber s positiveChamber)
                (hPositiveBackward t _)))))

end ClassicalFPP.SectionFive
