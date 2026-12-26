import ClassicalFPP.SectionFiveQuaternionicLowestComparison
import ClassicalFPP.SectionFiveQuaternionicReturnCoefficient
import ClassicalFPP.SectionFiveQuaternionicTraceEigen
import ClassicalFPP.SectionFiveQuaternionicTensorEquivariance
import ClassicalFPP.SectionFiveQuaternionicTotalWeights
import ClassicalFPP.SectionFiveQuaternionicRationalGallery
import ClassicalFPP.SectionFiveQuaternionicDefiningEvaluation
import ClassicalFPP.CorestrictionTensor
import ClassicalFPP.SectionFiveExchangeHighestCasimir
import ClassicalFPP.SectionFiveQuaternionicOrdinaryTensorFactorAction
import ClassicalFPP.SectionFiveQuaternionicOrdinaryFiniteMultiplicity
import ClassicalFPP.SectionFiveQuaternionicCompactRealPair
import ClassicalFPP.SectionFiveExchangeReverseFibre
import ClassicalFPP.SectionFiveExchangeLowestFrobenius
import ClassicalFPP.SectionFiveExchangeOrderedCasimir
import ClassicalFPP.SectionFiveQuaternionicEndLineCorrection
import ClassicalFPP.SectionFiveQuaternionicSelectedDeformation
import ClassicalFPP.SectionFiveQuaternionicProposition52
import ClassicalFPP.SectionFiveQuaternionicMovingReference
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

/-! Injectivity on the detecting type along the remaining chamber crossings. -/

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

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicChamberDegrees

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "Ray" => Set.Ici (0 : ℝ)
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

set_option maxHeartbeats 200000000 in
/-- For every regular family with the prescribed rank-one restrictions,
the product of the factors outside the central Levi is injective on the
multiplicity space of the detecting type. -/
theorem quaternionicChamber_detecting_injective (n m : ℕ) :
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
              (hPositiveBackward t _))))) := by
  classical
  intro s g₀ g globalCoordinates lam hlam F hs δ hδ σ hAdmissible hDetectingShiftCases τ hτweight
  intro chamberFamily ζ KS hKScomposition hKSforward hKSlocality positiveChamber leviOpposite
  intro hPositiveBackward hLeviRemainingActive hChamberEvaluationInjective
  intro hChamberLowestMultiplicity hRootLowestNonzero t
  have hChamberGradeAbs (a : QuaternionicOrdinaryChamber s) (i : Fin s) :
      |quaternionicChamberGrading a i| = ((a.1 i).val : ℝ) + 1 := by
    have hpos : (0 : ℝ) < ((a.1 i).val : ℝ) + 1 := by positivity
    rcases Int.units_eq_one_or (a.2 (a.1 i)) with hu | hu <;>
      simp only [quaternionicChamberGrading, hu, Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one, neg_mul, one_mul, abs_neg, abs_of_pos hpos]
  have hChamberGradePositive (a : QuaternionicOrdinaryChamber s) (j : Fin s) :
      0 < quaternionicChamberGrading a j ↔ 0 < ((a.2 (a.1 j) : ℤ) : ℝ) := by
    have hr : (0 : ℝ) < ((a.1 j).val : ℝ) + 1 := by positivity
    simp only [quaternionicChamberGrading, mul_pos_iff, hr, not_lt_of_gt hr,
      and_true, and_false, or_false]
  have hChamberExchangeSigns (a : QuaternionicOrdinaryChamber s) (e : Fin 2 ↪ Fin s)
      (j : Fin s) : 0 < quaternionicChamberGrading (quaternionicExchangeChamber s e a) j ↔
        0 < quaternionicChamberGrading a j := by
    rw [hChamberGradePositive, hChamberGradePositive]
    simp only [quaternionicExchangeChamber, Equiv.trans_apply, Equiv.swap_apply_self]
  have hChamberParameterSign (a : QuaternionicOrdinaryChamber s) (x : Fin s → ℝ) (j : Fin s) :
      quaternionicChamberExponents a x (a.1 j) =
        if 0 < quaternionicChamberGrading a j then x j else -x j := by
    rcases Int.units_eq_one_or (a.2 (a.1 j)) with hu | hu
    · have hp : 0 < quaternionicChamberGrading a j :=
        (hChamberGradePositive a j).mpr (by norm_num [hu])
      simp only [quaternionicChamberExponents, Equiv.symm_apply_apply, hu,
        Units.val_one, Int.cast_one, one_mul, if_pos hp]
    · have hn : ¬0 < quaternionicChamberGrading a j := by
        rw [hChamberGradePositive]
        norm_num [hu]
      simp only [quaternionicChamberExponents, Equiv.symm_apply_apply, hu,
        Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, if_neg hn]
  have hChamberPositiveAxisParameter (a : QuaternionicOrdinaryChamber s) (x : Fin s → ℝ)
      (p : Fin s ⊕ Fin s)
      (hp : 0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading a) p) :
      quaternionicChamberExponents a x (a.1 (Sum.elim id id p)) =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) x p := by
    rcases p with j | j
    · change 0 < quaternionicChamberGrading a j at hp
      change quaternionicChamberExponents a x (a.1 j) = x j
      rw [hChamberParameterSign, if_pos hp]
    · change 0 < -quaternionicChamberGrading a j at hp
      have hn : ¬0 < quaternionicChamberGrading a j := by linarith
      change quaternionicChamberExponents a x (a.1 j) = -x j
      rw [hChamberParameterSign, if_neg hn]
  have hChamberGradeNonzero (a : QuaternionicOrdinaryChamber s) (i : Fin s) :
      quaternionicChamberGrading a i ≠ 0 := by
    intro hz
    have h := hChamberGradeAbs a i
    rw [hz, abs_zero] at h
    have hi : (0 : ℝ) ≤ ((a.1 i).val : ℝ) := Nat.cast_nonneg _
    linarith
  have hChamberGradeAbsInjective (a : QuaternionicOrdinaryChamber s) :
      Function.Injective (fun i ↦ |quaternionicChamberGrading a i|) := by
    intro i j he
    change |quaternionicChamberGrading a i| = |quaternionicChamberGrading a j| at he
    rw [hChamberGradeAbs, hChamberGradeAbs] at he
    apply a.1.injective
    apply Fin.ext
    exact_mod_cast (add_right_cancel he)
  have hChamberGradeSignedInjective (a : QuaternionicOrdinaryChamber s) :
      Function.Injective (OrdinaryInduction.splitDiagonalWeights (R := ℝ)
        (quaternionicChamberGrading a)) := by
    intro p q he
    have hi : Sum.elim id id p = Sum.elim id id q := by
      apply hChamberGradeAbsInjective a
      have h := congrArg abs he
      cases p <;> cases q <;>
        simpa only [OrdinaryInduction.splitDiagonalWeights, Algebra.algebraMap_self, RingHom.id_apply,
          Sum.elim_inl, Sum.elim_inr, id_eq, abs_neg] using h
    rcases p with i | i <;> rcases q with j | j
    · exact congrArg Sum.inl hi
    · change i = j at hi
      subst j
      change quaternionicChamberGrading a i = -quaternionicChamberGrading a i at he
      exact False.elim (hChamberGradeNonzero a i (by linarith))
    · change i = j at hi
      subst j
      change -quaternionicChamberGrading a i = quaternionicChamberGrading a i at he
      exact False.elim (hChamberGradeNonzero a i (by linarith))
    · exact congrArg Sum.inr hi
  have hSignedOrderSign (x y : Fin s → ℝ)
      (hxy : ∀ p q : Fin s ⊕ Fin s,
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) x p <
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) x q ↔
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) y p <
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) y q)
      (i : Fin s) : 0 < x i ↔ 0 < y i := by
    have h := hxy (.inr i) (.inl i)
    change -x i < x i ↔ -y i < y i at h
    constructor
    · intro hi
      have hy := h.mp (by linarith)
      linarith
    · intro hi
      have hx := h.mpr (by linarith)
      linarith
  have hSignedOrderAbs (x y : Fin s → ℝ)
      (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
      (hxy : ∀ p q : Fin s ⊕ Fin s,
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) x p <
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) x q ↔
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) y p <
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) y q)
      (i j : Fin s) : |x i| < |x j| ↔ |y i| < |y j| := by
    have hnegative (k : Fin s) (hk : ¬0 < x k) : x k < 0 ∧ y k < 0 := by
      have hny : ¬0 < y k := fun h ↦ hk ((hSignedOrderSign x y hxy k).mpr h)
      exact ⟨lt_of_le_of_ne (le_of_not_gt hk) (hx k),
        lt_of_le_of_ne (le_of_not_gt hny) (hy k)⟩
    by_cases hi : 0 < x i <;> by_cases hj : 0 < x j
    · have hyi := (hSignedOrderSign x y hxy i).mp hi
      have hyj := (hSignedOrderSign x y hxy j).mp hj
      simpa only [OrdinaryInduction.splitDiagonalWeights, Algebra.algebraMap_self, RingHom.id_apply, Sum.elim_inl,
        abs_of_pos hi, abs_of_pos hj, abs_of_pos hyi, abs_of_pos hyj] using hxy (.inl i) (.inl j)
    · have hyi := (hSignedOrderSign x y hxy i).mp hi
      obtain ⟨hxj, hyj⟩ := hnegative j hj
      simpa only [OrdinaryInduction.splitDiagonalWeights, Algebra.algebraMap_self, RingHom.id_apply, Sum.elim_inl, Sum.elim_inr,
        abs_of_pos hi, abs_of_neg hxj, abs_of_pos hyi, abs_of_neg hyj] using hxy (.inl i) (.inr j)
    · obtain ⟨hxi, hyi⟩ := hnegative i hi
      have hyj := (hSignedOrderSign x y hxy j).mp hj
      simpa only [OrdinaryInduction.splitDiagonalWeights, Algebra.algebraMap_self, RingHom.id_apply, Sum.elim_inl, Sum.elim_inr,
        abs_of_neg hxi, abs_of_pos hj, abs_of_neg hyi, abs_of_pos hyj] using hxy (.inr i) (.inl j)
    · obtain ⟨hxi, hyi⟩ := hnegative i hi
      obtain ⟨hxj, hyj⟩ := hnegative j hj
      simpa only [OrdinaryInduction.splitDiagonalWeights, Algebra.algebraMap_self, RingHom.id_apply, Sum.elim_inr,
        abs_of_neg hxi, abs_of_neg hxj, abs_of_neg hyi, abs_of_neg hyj] using hxy (.inr i) (.inr j)
  have hAbsoluteRefinement (x c : Fin s → ℝ)
      (href : ∀ p q : Fin s ⊕ Fin s,
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) c p <
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) c q →
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) x p <
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) x q)
      (i j : Fin s) (hij : |c i| < |c j|) : |x i| < |x j| := by
    by_cases hj : 0 ≤ c j
    · have hi : c i < c j := by simpa only [abs_of_nonneg hj] using (le_abs_self (c i)).trans_lt hij
      have hni : -c i < c j := by simpa only [abs_of_nonneg hj] using (neg_le_abs (c i)).trans_lt hij
      have hx := href (.inl i) (.inl j) hi
      have hnx := href (.inr i) (.inl j) hni
      have habs : |x i| < x j := abs_lt.mpr ⟨by change -x i < x j at hnx; linarith, hx⟩
      exact habs.trans_le (le_abs_self (x j))
    · have hj' : c j < 0 := lt_of_not_ge hj
      have hi : c i < -c j := by simpa only [abs_of_neg hj'] using (le_abs_self (c i)).trans_lt hij
      have hni : -c i < -c j := by simpa only [abs_of_neg hj'] using (neg_le_abs (c i)).trans_lt hij
      have hx := href (.inl i) (.inr j) hi
      have hnx := href (.inr i) (.inr j) hni
      have habs : |x i| < -x j := abs_lt.mpr ⟨by change -x i < -x j at hnx; linarith, hx⟩
      exact habs.trans_le (neg_le_abs (x j))
  have hPermutationRankCard (π : Equiv.Perm (Fin s)) (i : Fin s) :
      (Finset.univ.filter (fun j ↦ π j < π i)).card = (π i).val := by
    have hmap : (Finset.univ.filter (fun j ↦ π j < π i)).map π.toEmbedding = Finset.Iio (π i) := by
      ext j
      constructor
      · intro hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
        exact Finset.mem_Iio.mpr (Finset.mem_filter.mp hk).2
      · intro hj
        refine Finset.mem_map.mpr ⟨π.symm j, ?_, π.apply_symm_apply j⟩
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
          using Finset.mem_Iio.mp hj
    calc
      (Finset.univ.filter (fun j ↦ π j < π i)).card =
          ((Finset.univ.filter (fun j ↦ π j < π i)).map π.toEmbedding).card :=
        (Finset.card_map π.toEmbedding).symm
      _ = (Finset.Iio (π i)).card := congrArg Finset.card hmap
      _ = (π i).val := Fin.card_Iio (π i)
  have hPermutationOrderUnique (π ρ : Equiv.Perm (Fin s))
      (horder : ∀ i j : Fin s, π i < π j ↔ ρ i < ρ j) : π = ρ := by
    have hmono : StrictMono (fun i ↦ ρ (π.symm i)) := by
      intro i j hij
      apply (horder _ _).mp
      simpa only [Equiv.apply_symm_apply] using hij
    apply Equiv.ext
    intro i
    have h := congrFun hmono.eq_id (π i)
    simpa only [Equiv.symm_apply_apply, id_eq] using h.symm
  have hPermutationSingleSwap (π ρ : Equiv.Perm (Fin s)) (u v : Fin s)
      (huv : π u < π v) (hvu : ρ v < ρ u)
      (hother : ∀ i j : Fin s, (i ≠ u ∧ i ≠ v) ∨ (j ≠ u ∧ j ≠ v) →
        (π i < π j ↔ ρ i < ρ j)) :
      (π v).val = (π u).val + 1 ∧ ρ = π.trans (Equiv.swap (π u) (π v)) := by
    have hne : u ≠ v := fun h ↦ (ne_of_lt huv) (congrArg π h)
    have hu : Finset.univ.filter (fun j ↦ ρ j < ρ u) =
        insert v (Finset.univ.filter (fun j ↦ π j < π u)) := by
      ext j
      by_cases hju : j = u
      · subst j
        simp [hne]
      by_cases hjv : j = v
      · subst j
        simp [hvu]
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        hjv, false_or] using (hother j u (Or.inl ⟨hju, hjv⟩)).symm
    have hv : Finset.univ.filter (fun j ↦ ρ j < ρ v) =
        (Finset.univ.filter (fun j ↦ π j < π v)).erase u := by
      ext j
      by_cases hju : j = u
      · subst j
        simp [not_lt_of_gt hvu]
      by_cases hjv : j = v
      · subst j
        simp
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        hju, ne_eq, not_false_eq_true, true_and] using (hother j v (Or.inl ⟨hju, hjv⟩)).symm
    have hnu : v ∉ Finset.univ.filter (fun j ↦ π j < π u) := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using not_lt_of_gt huv
    have hmv : u ∈ Finset.univ.filter (fun j ↦ π j < π v) := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using huv
    have hru : (ρ u).val = (π u).val + 1 := by
      rw [← hPermutationRankCard ρ u, hu, Finset.card_insert_of_notMem hnu,
        hPermutationRankCard π u]
    have hrv : (ρ v).val + 1 = (π v).val := by
      rw [← hPermutationRankCard ρ v, hv, Finset.card_erase_add_one hmv,
        hPermutationRankCard π v]
    have hadj : (π v).val = (π u).val + 1 := by
      have h₁ : (π u).val < (π v).val := huv
      have h₂ : (ρ v).val < (ρ u).val := hvu
      omega
    refine ⟨hadj, ?_⟩
    apply Equiv.ext
    intro i
    by_cases hiu : i = u
    · subst i
      simp only [Equiv.trans_apply, Equiv.swap_apply_left]
      apply Fin.ext
      omega
    by_cases hiv : i = v
    · subst i
      simp only [Equiv.trans_apply, Equiv.swap_apply_right]
      apply Fin.ext
      omega
    have hset : Finset.univ.filter (fun j ↦ π j < π i) =
        Finset.univ.filter (fun j ↦ ρ j < ρ i) := by
      ext j
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
        hother j i (Or.inr ⟨hiu, hiv⟩)
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (π.injective.ne hiu) (π.injective.ne hiv)]
    apply Fin.ext
    rw [← hPermutationRankCard π i, ← hPermutationRankCard ρ i, hset]
  have hRealAbsSignEq (x y : ℝ) (habs : |x| = |y|) (hsign : 0 < x ↔ 0 < y) : x = y := by
    rcases abs_eq_abs.mp habs with h | h
    · exact h
    · by_cases hx : 0 < x
      · have hy := hsign.mp hx
        linarith
      · have hy : ¬0 < y := fun hy ↦ hx (hsign.mpr hy)
        have hx' := le_of_not_gt hx
        have hy' := le_of_not_gt hy
        linarith
  have hChamberOrderUnique (a b : QuaternionicOrdinaryChamber s)
      (hab : ∀ p q : Fin s ⊕ Fin s,
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading a) p <
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading a) q ↔
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading b) p <
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading b) q) :
      a = b := by
    have hpositions (i j : Fin s) : a.1 i < a.1 j ↔ b.1 i < b.1 j := by
      have h := hSignedOrderAbs (quaternionicChamberGrading a) (quaternionicChamberGrading b)
        (hChamberGradeNonzero a) (hChamberGradeNonzero b) hab i j
      simpa only [hChamberGradeAbs, add_lt_add_iff_right, Nat.cast_lt, Fin.val_fin_lt] using h
    have hp : a.1 = b.1 := hPermutationOrderUnique a.1 b.1 hpositions
    have hsigns (i : Fin s) : a.2 (a.1 i) = b.2 (b.1 i) := by
      have h := hSignedOrderSign (quaternionicChamberGrading a)
        (quaternionicChamberGrading b) hab i
      have hpa : (0 : ℝ) < ((a.1 i).val : ℝ) + 1 := by positivity
      have hpb : (0 : ℝ) < ((b.1 i).val : ℝ) + 1 := by positivity
      rcases Int.units_eq_one_or (a.2 (a.1 i)) with ha | ha <;>
        rcases Int.units_eq_one_or (b.2 (b.1 i)) with hb | hb
      · exact ha.trans hb.symm
      · have hna : 0 < quaternionicChamberGrading a i := by
          simpa only [quaternionicChamberGrading, ha, Units.val_one, Int.cast_one, one_mul] using hpa
        have hnb : ¬0 < quaternionicChamberGrading b i := by
          simpa only [quaternionicChamberGrading, hb, Units.val_neg, Units.val_one,
            Int.cast_neg, Int.cast_one, neg_one_mul, not_lt] using (neg_nonpos.mpr hpb.le)
        exact False.elim (hnb (h.mp hna))
      · have hna : ¬0 < quaternionicChamberGrading a i := by
          simpa only [quaternionicChamberGrading, ha, Units.val_neg, Units.val_one,
            Int.cast_neg, Int.cast_one, neg_one_mul, not_lt] using (neg_nonpos.mpr hpa.le)
        have hnb : 0 < quaternionicChamberGrading b i := by
          simpa only [quaternionicChamberGrading, hb, Units.val_one, Int.cast_one, one_mul] using hpb
        exact False.elim (hna (h.mpr hnb))
      · exact ha.trans hb.symm
    apply Prod.ext hp
    funext j
    simpa only [← hp, Equiv.apply_symm_apply] using hsigns (a.1.symm j)
  let galleryStart := quaternionicChamberGrading leviOpposite
  let galleryFinish := quaternionicChamberGrading
    (quaternionicOppositeChamber s positiveChamber)
  obtain ⟨galleryEndpoint, hGalleryEndpointOrder, hGallerySingleWall⟩ :=
    exists_fineSplitFlag_endpoint_with_single_wall galleryStart galleryFinish
      (hChamberGradeSignedInjective leviOpposite)
      (hChamberGradeSignedInjective (quaternionicOppositeChamber s positiveChamber))
  have hGalleryEndpointRegular := signedFlag_injective_of_same_order
    (hChamberGradeSignedInjective (quaternionicOppositeChamber s positiveChamber))
    (fun p q ↦ (hGalleryEndpointOrder p q).symm)
  obtain ⟨galleryLength, galleryTimes, hGalleryTimes⟩ :=
    signedFlagWall_ordered_parameters galleryStart galleryEndpoint
  let galleryRow (u : ℝ) := (1 - u) • galleryStart + u • galleryEndpoint
  obtain ⟨gallerySamples, hGallerySamples, hGalleryFirst, hGalleryLast, hGalleryWalls⟩ :=
    signedFlagWall_chambers galleryStart galleryEndpoint
      (hChamberGradeSignedInjective leviOpposite) hGalleryEndpointRegular galleryTimes hGalleryTimes
  have hRegularSampleNonzero (j : Fin (galleryLength + 1)) (k : Fin s) :
      galleryRow (gallerySamples j) k ≠ 0 := by
    intro hzero
    have h : (Sum.inl k : Fin s ⊕ Fin s) = Sum.inr k := (hGallerySamples j).2
      (by change galleryRow (gallerySamples j) k = -galleryRow (gallerySamples j) k
          rw [hzero, neg_zero])
    cases h
  have hRegularFlagChamber (x : Fin s → ℝ)
      (hx : Function.Injective (OrdinaryInduction.splitDiagonalWeights (R := ℝ) x)) :
      ∃ a : QuaternionicOrdinaryChamber s, ∀ p q : Fin s ⊕ Fin s,
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading a) p <
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading a) q ↔
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) x p <
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) x q := by
    have hne (i : Fin s) : x i ≠ 0 := by
      intro hi
      have he : (Sum.inl i : Fin s ⊕ Fin s) = Sum.inr i :=
        hx (by change x i = -x i; rw [hi, neg_zero])
      cases he
    have habs : Function.Injective (fun i ↦ |x i|) := by
      intro i j hij
      rcases abs_eq_abs.mp hij with he | he
      · exact Sum.inl.inj (hx he)
      · have h : (Sum.inl i : Fin s ⊕ Fin s) = Sum.inr j := hx he
        cases h
    let p := Tuple.sort (fun i ↦ |x i|)
    have hsort : StrictMono (fun i ↦ |x (p i)|) := by
      intro i j hij
      refine lt_of_le_of_ne (Tuple.monotone_sort (fun i ↦ |x i|) hij.le) ?_
      intro he
      exact (ne_of_lt hij) (p.injective (habs he))
    let a : QuaternionicOrdinaryChamber s :=
      (p.symm, fun i ↦ if 0 < x (p i) then 1 else -1)
    let r (i : Fin s) : ℝ := ((p.symm i).val : ℝ) + 1
    have hr (i j : Fin s) : r i < r j ↔ |x i| < |x j| := by
      have h := hsort.lt_iff_lt (a := p.symm i) (b := p.symm j)
      simpa only [r, Function.comp_apply, Equiv.apply_symm_apply,
        add_lt_add_iff_right, Nat.cast_lt, Fin.val_fin_lt] using h.symm
    have hg (i : Fin s) : quaternionicChamberGrading a i =
        if 0 < x i then r i else -r i := by
      by_cases hi : 0 < x i <;>
        simp [a, quaternionicChamberGrading, r, hi]
    have hsigned (u : Fin s ⊕ Fin s) :
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading a) u =
          if 0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ) x u then
            r (Sum.elim id id u) else -r (Sum.elim id id u) := by
      rcases u with i | i
      · exact hg i
      · change -quaternionicChamberGrading a i = if 0 < -x i then r i else -r i
        rw [hg]
        by_cases hi : 0 < x i
        · have hn : ¬0 < -x i := by linarith
          simp only [if_pos hi, if_neg hn]
        · have hn : 0 < -x i := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hi) (hne i))
          simp only [if_neg hi, if_pos hn, neg_neg]
    have hmag (u : Fin s ⊕ Fin s) :
        |OrdinaryInduction.splitDiagonalWeights (R := ℝ) x u| = |x (Sum.elim id id u)| := by
      cases u <;> simp only [OrdinaryInduction.splitDiagonalWeights, Algebra.algebraMap_self, RingHom.id_apply, id_eq, Sum.elim_inl,
        Sum.elim_inr, abs_neg]
    have hsignOrder (u v U V : ℝ) (hu : u ≠ 0) (hv : v ≠ 0)
        (hU : 0 < U) (hV : 0 < V)
        (hUV : U < V ↔ |u| < |v|) (hVU : V < U ↔ |v| < |u|) :
        (if 0 < u then U else -U) < (if 0 < v then V else -V) ↔ u < v := by
      by_cases hup : 0 < u <;> by_cases hvp : 0 < v
      · simpa only [if_pos hup, if_pos hvp, abs_of_pos hup, abs_of_pos hvp] using hUV
      · have hvn : v < 0 := lt_of_le_of_ne (le_of_not_gt hvp) hv
        simp only [if_pos hup, if_neg hvp]
        exact iff_of_false (by linarith) (by linarith)
      · have hun : u < 0 := lt_of_le_of_ne (le_of_not_gt hup) hu
        simp only [if_neg hup, if_pos hvp]
        exact iff_of_true (by linarith) (by linarith)
      · have hun : u < 0 := lt_of_le_of_ne (le_of_not_gt hup) hu
        have hvn : v < 0 := lt_of_le_of_ne (le_of_not_gt hvp) hv
        simpa only [if_neg hup, if_neg hvp, neg_lt_neg_iff,
          abs_of_neg hun, abs_of_neg hvn] using hVU
    refine ⟨a, fun u v ↦ ?_⟩
    rw [hsigned, hsigned]
    apply hsignOrder
    · rcases u with i | i
      · exact hne i
      · exact neg_ne_zero.mpr (hne i)
    · rcases v with i | i
      · exact hne i
      · exact neg_ne_zero.mpr (hne i)
    · dsimp [r]
      positivity
    · dsimp [r]
      positivity
    · simpa only [hmag] using hr (Sum.elim id id u) (Sum.elim id id v)
    · simpa only [hmag] using hr (Sum.elim id id v) (Sum.elim id id u)
  choose galleryChamber hGalleryChamber using
    (fun i ↦ hRegularFlagChamber (galleryRow (gallerySamples i)) (hGallerySamples i).2)
  have hGalleryChamberFirst (p q : Fin s ⊕ Fin s) :
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (quaternionicChamberGrading (galleryChamber 0)) p <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (quaternionicChamberGrading (galleryChamber 0)) q ↔
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) galleryStart p <
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) galleryStart q :=
    (hGalleryChamber 0 p q).trans (hGalleryFirst p q)
  have hGalleryChamberLast (p q : Fin s ⊕ Fin s) :
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (quaternionicChamberGrading (galleryChamber (Fin.last galleryLength))) p <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (quaternionicChamberGrading (galleryChamber (Fin.last galleryLength))) q ↔
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) galleryFinish p <
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) galleryFinish q :=
    ((hGalleryChamber (Fin.last galleryLength) p q).trans (hGalleryLast p q)).trans
      (hGalleryEndpointOrder p q)
  have hGalleryFirstExact : galleryChamber 0 = leviOpposite :=
    hChamberOrderUnique _ _ hGalleryChamberFirst
  have hGalleryLastExact : galleryChamber (Fin.last galleryLength) =
      quaternionicOppositeChamber s positiveChamber :=
    hChamberOrderUnique _ _ hGalleryChamberLast
  have hGalleryPositionOrder (i : Fin (galleryLength + 1)) (j k : Fin s) :
      (galleryChamber i).1 j < (galleryChamber i).1 k ↔
        |galleryRow (gallerySamples i) j| < |galleryRow (gallerySamples i) k| := by
    have h := hSignedOrderAbs (quaternionicChamberGrading (galleryChamber i))
      (galleryRow (gallerySamples i)) (hChamberGradeNonzero _)
      (hRegularSampleNonzero i) (hGalleryChamber i) j k
    simpa only [hChamberGradeAbs, add_lt_add_iff_right, Nat.cast_lt, Fin.val_fin_lt] using h
  have hGalleryAbsoluteRefinements (i : Fin galleryLength) (j k : Fin s)
      (hjk : |galleryRow (galleryTimes i) j| < |galleryRow (galleryTimes i) k|) :
      |galleryRow (gallerySamples i.castSucc) j| < |galleryRow (gallerySamples i.castSucc) k| ∧
        |galleryRow (gallerySamples i.succ) j| < |galleryRow (gallerySamples i.succ) k| :=
    ⟨hAbsoluteRefinement _ _ (fun p q h ↦ ((hGalleryWalls i).2.2 p q h).1) j k hjk,
      hAbsoluteRefinement _ _ (fun p q h ↦ ((hGalleryWalls i).2.2 p q h).2) j k hjk⟩
  have hSignedAbsoluteWeight (x : Fin s → ℝ) (p : Fin s ⊕ Fin s) :
      |OrdinaryInduction.splitDiagonalWeights (R := ℝ) x p| = |x (Sum.elim id id p)| := by
    cases p <;> simp only [OrdinaryInduction.splitDiagonalWeights, Algebra.algebraMap_self, RingHom.id_apply, id_eq, Sum.elim_inl,
      Sum.elim_inr, abs_neg]
  have hSignedOppositeWeight (x : Fin s → ℝ) (p : Fin s ⊕ Fin s) :
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) x (oppositeSignedSplitAxis p) =
        -OrdinaryInduction.splitDiagonalWeights (R := ℝ) x p := by
    cases p <;> simp only [oppositeSignedSplitAxis, OrdinaryInduction.splitDiagonalWeights,
      Sum.elim_inl, Sum.elim_inr, neg_neg]
  have hSignedOppositeAxis (p : Fin s ⊕ Fin s) :
      Sum.elim id id (oppositeSignedSplitAxis p) = Sum.elim id id p := by cases p <;> rfl
  have hSignedOrderPositiveAxis (x y : Fin s → ℝ)
      (hxy : ∀ p q : Fin s ⊕ Fin s,
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) x p <
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) x q ↔
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) y p <
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) y q)
      (p : Fin s ⊕ Fin s) :
      0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ) x p ↔
        0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ) y p := by
    have h := hxy (oppositeSignedSplitAxis p) p
    simp only [hSignedOppositeWeight] at h
    constructor
    · intro hp
      have hy := h.mp (by linarith)
      linarith
    · intro hp
      have hx := h.mpr (by linarith)
      linarith
  have hGalleryPositiveRefinement (i : Fin galleryLength) (p : Fin s ⊕ Fin s)
      (hp : 0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (galleryTimes i)) p) :
      0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (gallerySamples i.castSucc)) p ∧
        0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (gallerySamples i.succ)) p := by
    have hwall : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (galleryRow (galleryTimes i)) (oppositeSignedSplitAxis p) <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (galleryTimes i)) p := by
      rw [hSignedOppositeWeight]
      linarith
    have h := (hGalleryWalls i).2.2 (oppositeSignedSplitAxis p) p hwall
    simp only [hSignedOppositeWeight] at h
    constructor <;> linarith [h.1, h.2]
  have hGalleryNegativeRefinement (i : Fin galleryLength) (p : Fin s ⊕ Fin s)
      (hp : OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (galleryTimes i)) p < 0) :
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (gallerySamples i.castSucc)) p < 0 ∧
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (gallerySamples i.succ)) p < 0 := by
    have hn : 0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ)
        (galleryRow (galleryTimes i)) (oppositeSignedSplitAxis p) := by
      rw [hSignedOppositeWeight]
      linarith
    have hs := hGalleryPositiveRefinement i (oppositeSignedSplitAxis p) hn
    simp only [hSignedOppositeWeight] at hs
    constructor <;> linarith [hs.1, hs.2]
  have hGallerySignRefinement (i : Fin galleryLength) (p : Fin s ⊕ Fin s)
      (hp : OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (galleryTimes i)) p ≠ 0) :
      (0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (gallerySamples i.castSucc)) p ↔
        0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (galleryTimes i)) p) ∧
      (0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (gallerySamples i.succ)) p ↔
        0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (galleryTimes i)) p) := by
    rcases lt_or_gt_of_ne hp with h | h
    · have hs := hGalleryNegativeRefinement i p h
      exact ⟨iff_of_false (not_lt_of_gt hs.1) (not_lt_of_gt h),
        iff_of_false (not_lt_of_gt hs.2) (not_lt_of_gt h)⟩
    · have hs := hGalleryPositiveRefinement i p h
      exact ⟨iff_of_true hs.1 h, iff_of_true hs.2 h⟩
  have hGalleryRootRight (i : Fin galleryLength) (p q : Fin s ⊕ Fin s)
      (hpq : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (galleryRow (gallerySamples i.castSucc)) p <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (galleryRow (gallerySamples i.castSucc)) q)
      (hc : OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (galleryTimes i)) p =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (galleryTimes i)) q) :
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (gallerySamples i.succ)) q <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (gallerySamples i.succ)) p := by
    have ht := ((hGalleryTimes (galleryTimes i)).mp ⟨i, rfl⟩).1
    have hleft := (signedFlagWall_order_on_both_sides galleryStart galleryEndpoint p q
      ht (hGalleryWalls i).1 (hGalleryWalls i).2.1 hc).1.mp hpq
    have hrevtime : 1 - galleryTimes i ∈ Set.Ioo (0 : ℝ) 1 := by
      constructor <;> linarith [ht.1, ht.2]
    have hreverse : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          ((1 - (1 - galleryTimes i)) • galleryEndpoint +
            (1 - galleryTimes i) • galleryStart) q =
          OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          ((1 - (1 - galleryTimes i)) • galleryEndpoint +
            (1 - galleryTimes i) • galleryStart) p := by
      rw [show 1 - (1 - galleryTimes i) = galleryTimes i by ring, add_comm]
      exact hc.symm
    have hright := signedFlagWall_crossing_oriented galleryEndpoint galleryStart q p
      (1 - galleryTimes i) hrevtime hleft hreverse
    exact (signedFlagWall_order_on_both_sides galleryStart galleryEndpoint q p
      ht (hGalleryWalls i).1 (hGalleryWalls i).2.1 hc.symm).2.mpr hright
  have hGalleryWallActive (i : Fin galleryLength) (p q : Fin s ⊕ Fin s)
      (hpq : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (galleryRow (gallerySamples i.castSucc)) p <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (galleryRow (gallerySamples i.castSucc)) q)
      (hc : OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (galleryTimes i)) p =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (galleryTimes i)) q) :
      ζ p < ζ q := by
    have ht := ((hGalleryTimes (galleryTimes i)).mp ⟨i, rfl⟩).1
    have hleft := (signedFlagWall_order_on_both_sides galleryStart galleryEndpoint p q
      ht (hGalleryWalls i).1 (hGalleryWalls i).2.1 hc).1.mp hpq
    have hright := (signedFlagWall_order_on_both_sides galleryStart galleryEndpoint q p
      ht (hGalleryWalls i).1 (hGalleryWalls i).2.1 hc.symm).2.mp
        (hGalleryRootRight i p q hpq hc)
    exact hLeviRemainingActive p q hleft ((hGalleryEndpointOrder q p).mp hright)
  letI chamberTensorGroup (degrees : Weight s) :
      AddCommGroup (⨂[ℂ] j : Fin s, Sym[ℂ]^(degrees j) (ℂ × ℂ)) :=
    Module.addCommMonoidToAddCommGroup ℂ
  have hTensorFactorReindex (a : QuaternionicOrdinaryChamber s) (i : Fin s)
      (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
      (PiTensorProduct.reindex ℂ (fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ))
        a.1).toLinearMap.comp (quaternionicSymmetricTensorFactorLieAction lam i X) =
        (quaternionicSymmetricTensorFactorLieAction (quaternionicChamberDegrees a lam)
          (a.1 i) X).comp
          (PiTensorProduct.reindex ℂ (fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ))
            a.1).toLinearMap := by
    apply LinearMap.ext_on_range (PiTensorProduct.span_tprod_eq_top (R := ℂ)
      (s := fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)))
    intro v
    unfold quaternionicChamberDegrees
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      quaternionicSymmetricTensorFactorLieAction_tprod, PiTensorProduct.reindex_tprod]
    apply congrArg (PiTensorProduct.tprod ℂ)
    let updated (k : Fin s) := fun j ↦ Function.update v k
      (quaternionicCompactLineSymmetricLieAction (lam k) X (v k)) (a.1.symm j)
    refine (congrArg updated (a.1.symm_apply_apply i).symm).trans ?_
    exact Function.update_comp_eq_of_injective' v a.1.symm.injective (a.1 i)
        (quaternionicCompactLineSymmetricLieAction (lam (a.1.symm (a.1 i))) X
          (v (a.1.symm (a.1 i))))
  have hTensorFactorReindexInverse (a : QuaternionicOrdinaryChamber s) (i : Fin s)
      (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
      (z : ⨂[ℂ] j : Fin s, Sym[ℂ]^(quaternionicChamberDegrees a lam j) (ℂ × ℂ)) :
      (PiTensorProduct.reindex ℂ (fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)) a.1).symm
          (quaternionicSymmetricTensorFactorLieAction (quaternionicChamberDegrees a lam)
            (a.1 i) X z) =
        quaternionicSymmetricTensorFactorLieAction lam i X
          ((PiTensorProduct.reindex ℂ (fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ))
            a.1).symm z) := by
    apply (PiTensorProduct.reindex ℂ (fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)) a.1).injective
    have h := LinearMap.congr_fun (hTensorFactorReindex a i X)
      ((PiTensorProduct.reindex ℂ (fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)) a.1).symm z)
    unfold quaternionicChamberDegrees at h ⊢
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] using h.symm
  have hTensorHighestReindex (a : QuaternionicOrdinaryChamber s) :
      PiTensorProduct.reindex ℂ (fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)) a.1
          (quaternionicResidualCoefficientHighest lam) =
        quaternionicResidualCoefficientHighest (quaternionicChamberDegrees a lam) := by
    simp only [quaternionicResidualCoefficientHighest, PiTensorProduct.reindex_tprod,
      quaternionicChamberDegrees] <;> rfl
  have hChamberFibreHighest (a : QuaternionicOrdinaryChamber s) :
      quaternionicChamberFibreCoordinates s m lam a
          ((quaternionicResidualOrdinaryFullCoefficientCoordinates s m
            (quaternionicChamberDegrees a lam)).symm
            (quaternionicResidualCoefficientHighest (quaternionicChamberDegrees a lam))) =
        quaternionicResidualCoefficientHighest lam := by
    change (PiTensorProduct.reindex ℂ (fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)) a.1).symm
        ((quaternionicResidualOrdinaryFullCoefficientCoordinates s m
          (quaternionicChamberDegrees a lam))
          ((quaternionicResidualOrdinaryFullCoefficientCoordinates s m
            (quaternionicChamberDegrees a lam)).symm _)) = _
    rw [LinearEquiv.apply_symm_apply, ← hTensorHighestReindex,
      LinearEquiv.symm_apply_apply]
  have hChamberFibreLine (a : QuaternionicOrdinaryChamber s) (i : Fin s)
      (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
      (z : (quaternionicResidualOrdinarySymmetricCoefficient s m
        (quaternionicChamberDegrees a lam)).V) :
      quaternionicChamberFibreCoordinates s m lam a
          ((quaternionicResidualOrdinarySymmetricCoefficient s m
            (quaternionicChamberDegrees a lam)).action
            (quaternionicOrdinaryLineLift s m (a.1 i)
              (quaternionicCompactLineDefiningMatrix X)) z) =
        quaternionicSymmetricTensorFactorLieAction lam i X
          (quaternionicChamberFibreCoordinates s m lam a z) := by
    change (PiTensorProduct.reindex ℂ (fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)) a.1).symm
        ((quaternionicResidualOrdinaryFullCoefficientCoordinates s m
          (quaternionicChamberDegrees a lam)) (_)) = _
    exact (congrArg (PiTensorProduct.reindex ℂ
        (fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)) a.1).symm
      (quaternionicOrdinaryCoefficientCoordinates_lineLift s m
        (quaternionicChamberDegrees a lam) (a.1 i) X z)).trans
        (hTensorFactorReindexInverse a i X _)
  have hTensorProductReindex (a : QuaternionicOrdinaryChamber s)
      (q : Fin s → Matrix.symplecticGroup (Fin 1) ℂ)
      (z : ⨂[ℂ] j : Fin s, Sym[ℂ]^(quaternionicChamberDegrees a lam j) (ℂ × ℂ)) :
      (PiTensorProduct.reindex ℂ (fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)) a.1).symm
          (PiTensorProduct.map (fun j ↦ symmetricPowerLinearMap
            (symplecticLinePairAction (q (a.1.symm j)).val)
            (quaternionicChamberDegrees a lam j)) z) =
        PiTensorProduct.map (fun j ↦ symmetricPowerLinearMap
          (symplecticLinePairAction (q j).val) (lam j))
          ((PiTensorProduct.reindex ℂ (fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)) a.1).symm z) := by
    exact
      (PiTensorProduct.map_reindex_symm (R := ℂ)
        (fun j : Fin s ↦ symmetricPowerLinearMap (symplecticLinePairAction (q j).val) (lam j))
        a.1 z).symm
  have hFullCoefficientProduct (degrees : Weight s)
      (q : (Fin s → Matrix.symplecticGroup (Fin 1) ℂ) × Matrix.symplecticGroup (Fin m) ℂ)
      (z : (quaternionicResidualOrdinarySymmetricCoefficient s m degrees).V) :
      quaternionicResidualOrdinaryFullCoefficientCoordinates s m degrees
          (atPoint (quaternionicOrdinaryCompactProductEval s m
            (quaternionicResidualRegularParameters s) q)
            (quaternionicResidualOrdinarySymmetricCoefficient s m degrees).coaction z) =
        PiTensorProduct.map (fun j ↦ symmetricPowerLinearMap
          (symplecticLinePairAction (q.1 j).val) (degrees j))
          (quaternionicResidualOrdinaryFullCoefficientCoordinates s m degrees z) := by
    let B := quaternionicResidualOrdinaryCompactCoordinates s m (quaternionicResidualRegularParameters s)
    letI : CommRing B := inferInstance
    letI : Algebra ℂ B := inferInstance
    letI : Module ℂ B := Algebra.toModule
    letI : HopfAlgebra ℂ B := inferInstance
    have hcoords :=
      (pairTensorFoldEquivariantCoordinates
        (P := quaternionicResidualOrdinaryLeviPair s m (quaternionicResidualRegularParameters s))
        (fun j : Fin s ↦ quaternionicResidualOrdinarySymmetricLine s m j (degrees j))
        (fun j ↦ Sym[ℂ]^(degrees j) (ℂ × ℂ))
        (fun j ↦ quaternionicResidualOrdinarySymmetricLineCoordinates s m j (degrees j))).property.1
        (quaternionicOrdinaryCompactProductEval s m (quaternionicResidualRegularParameters s) q)
        (fun j ↦ symmetricPowerLinearMap (symplecticLinePairAction (q.1 j).val) (degrees j))
        (fun j u ↦ quaternionicResidualOrdinarySymmetricLineCoordinates_atSymplecticProduct
          s m q j (degrees j) u)
    exact LinearMap.congr_fun hcoords z
  have hNativePermutationValue {r : ℕ} (e : Equiv.Perm (Fin r))
      (v : PiLp 2 (fun _ : Fin r ↦ ℍ)) (j : Fin r) :
      endQuaternionComplexDefiningRepresentation (endQuaternionPermutation e, 1) v j =
        v (e.symm j) := by
    simp [endQuaternionComplexDefiningRepresentation, endQuaternionComplexDefiningAction,
      endQuaternionPermutation, Equiv.piCongrLeft']
  have hNativePermutationMatrix {r : ℕ} (e : Equiv.Perm (Fin r))
      (z : Fin r ⊕ Fin r → ℂ) (j : Fin r ⊕ Fin r) :
      (endQuaternionMatrix r (endQuaternionPermutation e)).mulVec z j =
        z ((Equiv.sumCongr e.symm e.symm) j) := by
    rw [endQuaternionMatrix_mulVec]
    cases j with
    | inl j =>
      rw [endQuaternionCoordinates_inl, hNativePermutationValue]
      exact congrFun ((endQuaternionCoordinates r).apply_symm_apply z) (.inl (e.symm j))
    | inr j =>
      rw [endQuaternionCoordinates_inr, hNativePermutationValue]
      exact congrFun ((endQuaternionCoordinates r).apply_symm_apply z) (.inr (e.symm j))
  have hNativePermutationEntry {r : ℕ} (e : Equiv.Perm (Fin r))
      (u v : Fin r ⊕ Fin r) :
      endQuaternionMatrix r (endQuaternionPermutation e) u v =
        (Pi.single v (1 : ℂ) : Fin r ⊕ Fin r → ℂ) ((Equiv.sumCongr e.symm e.symm) u) := by
    simpa only [Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply] using
      hNativePermutationMatrix e (Pi.single v (1 : ℂ)) u
  have hCompactMatrixCovariance {r : ℕ} {V : Type}
      [AddCommGroup V] [Module ℂ V]
      (c : RationalRepresentation (quaternionicCompactCoordinateAlgebra r) V)
      (G : Matrix.symplecticGroup (Fin r) ℂ) (X Y : LieAlgebra.Symplectic.sp (Fin r) ℂ)
      (hY : ∀ u, Y.val.mulVec (G.val.mulVec u) = G.val.mulVec (X.val.mulVec u)) (v : V) :
      quaternionicCompactMatrixAction r c Y (quaternionicCompactSymplecticRepresentation r c G v) =
        quaternionicCompactSymplecticRepresentation r c G (quaternionicCompactMatrixAction r c X v) := by
    let E := quaternionicCompactDefiningLieEquiv r
    let q := WithConv.toConv (quaternionicCompactComplexEval r G)
    let D := E.symm X
    have hsurj : Function.Surjective G.val.mulVec := by
      intro u
      refine ⟨(G⁻¹).val.mulVec u, ?_⟩
      have hi : G.val * (G⁻¹).val = 1 :=
        congrArg Subtype.val (mul_inv_cancel G)
      rw [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]
    have hmatrix : E (conjugateTangent q D) = Y := by
      letI := quaternionicCompactBlockDefining r
      have hpoint (u : Fin r ⊕ Fin r → ℂ) :
          atPoint q.ofConv (quaternionicCompactBlockDefining r) u =
            G.val.mulVec u := by
        rw [quaternionicCompactBlockDefining_atPoint,
          quaternionicCompactComplexEval_matrix]
      have hlie (Z : AlgebraicGroupLieAlgebra ℂ
          (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r))
          (u : Fin r ⊕ Fin r → ℂ) :
          lieAction (Fin r ⊕ Fin r → ℂ) Z u = (E Z).val.mulVec u :=
        quaternionicCompactBlockDefining_symplecticAction r Z u
      have hcov (u : Fin r ⊕ Fin r → ℂ) :
          (E (conjugateTangent q D)).val.mulVec (G.val.mulVec u) =
            G.val.mulVec (X.val.mulVec u) := by
        have h := lieAction_conjugate_atPoint
          (quaternionicCompactBlockDefining r) q D u
        rw [hpoint, hlie, hlie, hpoint] at h
        simpa only [D, E.apply_symm_apply] using h
      have hall (u : Fin r ⊕ Fin r → ℂ) :
          (E (conjugateTangent q D)).val.mulVec u = Y.val.mulVec u := by
        obtain ⟨z, rfl⟩ := hsurj u
        exact (hcov z).trans (hY z).symm
      apply Subtype.ext
      ext i j
      simpa only [Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply] using
        congrFun (hall (Pi.single j (1 : ℂ))) i
    have htangent : conjugateTangent q D = E.symm Y := by
      apply E.injective
      exact hmatrix.trans (E.apply_symm_apply Y).symm
    letI := c
    have h := lieAction_conjugate_atPoint c q D v
    rw [htangent] at h
    change quaternionicCompactMatrixAction r c Y (atPoint q.ofConv c v) =
      atPoint q.ofConv c (quaternionicCompactMatrixAction r c X v) at h
    simpa only [quaternionicCompactSymplecticRepresentation_apply] using h
  have hNativePermutationCovariance {r : ℕ} {V : Type}
      [AddCommGroup V] [Module ℂ V]
      (c : RationalRepresentation (quaternionicCompactCoordinateAlgebra r) V)
      (e : Equiv.Perm (Fin r)) (X : LieAlgebra.Symplectic.sp (Fin r) ℂ)
      (v : V) :
      quaternionicCompactMatrixAction r c (symplecticCoordinateLieEquiv e X)
          (quaternionicCompactSymplecticRepresentation r c
            (endQuaternionSymplecticHom r (endQuaternionPermutation e)) v) =
        quaternionicCompactSymplecticRepresentation r c
          (endQuaternionSymplecticHom r (endQuaternionPermutation e))
          (quaternionicCompactMatrixAction r c X v) := by
    let G := endQuaternionSymplecticHom r (endQuaternionPermutation e)
    let Y := symplecticCoordinateLieEquiv e X
    let e' : (Fin r ⊕ Fin r) ≃ (Fin r ⊕ Fin r) := Equiv.sumCongr e e
    have hG (z : Fin r ⊕ Fin r → ℂ) (j : Fin r ⊕ Fin r) :
        G.val.mulVec z j = z (e'.symm j) :=
      hNativePermutationMatrix e z j
    have hY (u : Fin r ⊕ Fin r → ℂ) :
        Y.val.mulVec (G.val.mulVec u) = G.val.mulVec (X.val.mulVec u) := by
      have hround : LinearEquiv.funCongrLeft ℂ ℂ e' (G.val.mulVec u) = u := by
        ext j
        change G.val.mulVec u (e' j) = u j
        rw [hG, e'.symm_apply_apply]
      have h := LinearMap.congr_fun
        (Matrix.mulVecLin_reindex e' e' X.val) (G.val.mulVec u)
      change Y.val.mulVec (G.val.mulVec u) =
        LinearEquiv.funCongrLeft ℂ ℂ e'.symm
          (X.val.mulVec (LinearEquiv.funCongrLeft ℂ ℂ e'
            (G.val.mulVec u))) at h
      rw [hround] at h
      exact h.trans (funext fun j ↦ (hG (X.val.mulVec u) j).symm)
    exact hCompactMatrixCovariance c G X Y hY v
  have hQuarterTurnCompactCovariance {r : ℕ} {V : Type}
      [AddCommGroup V] [Module ℂ V]
      (c : RationalRepresentation (quaternionicCompactCoordinateAlgebra r) V)
      (X : LieAlgebra.Symplectic.sp (Fin r) ℂ) (v : V) :
      quaternionicCompactMatrixAction r c X
          (quaternionicCompactSymplecticRepresentation r c (symplecticSignConjugatingElement (Fin r)) v) =
        quaternionicCompactSymplecticRepresentation r c (symplecticSignConjugatingElement (Fin r))
          (quaternionicCompactMatrixAction r c (exchangeSignLieEquiv (Fin r) X) v) := by
    let Q := symplecticSignConjugatingElement (Fin r)
    let D := symplecticSignMatrix (Fin r) ℂ
    have hM : X.val * Q.val = Q.val * (exchangeSignLieEquiv (Fin r) X).val := by
      rw [exchangeSignLieEquiv_val]
      change X.val * (Complex.I • D) = (Complex.I • D) * (D * X.val * D)
      simp only [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc
        _ = (D * D) * (X.val * D) := by rw [symplecticSignMatrix_square, Matrix.one_mul]
        _ = _ := by noncomm_ring
    refine hCompactMatrixCovariance c Q (exchangeSignLieEquiv (Fin r) X) X ?_ v
    intro u
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM]
  have hLineProductValue {r : ℕ}
      (q : Fin r → Matrix.symplecticGroup (Fin 1) ℂ)
      (z : Fin r ⊕ Fin r → ℂ) (j : Fin r ⊕ Fin r) :
      (symplecticLineProduct (Fin r) ℂ q).val.mulVec z j =
        (q (Sum.elim id id j)).val
            (Sum.elim (fun _ ↦ Sum.inl (0 : Fin 1)) (fun _ ↦ Sum.inr (0 : Fin 1)) j)
            (.inl 0) * z (.inl (Sum.elim id id j)) +
          (q (Sum.elim id id j)).val
            (Sum.elim (fun _ ↦ Sum.inl (0 : Fin 1)) (fun _ ↦ Sum.inr (0 : Fin 1)) j)
            (.inr 0) * z (.inr (Sum.elim id id j)) := by
    cases j <;>
      simp [symplecticLineProduct, symplecticLineProductMatrix,
        Matrix.coe_reindexRingEquiv, Matrix.reindex_apply, symplecticLineIndices,
        Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.blockDiagonal_apply]
  have hNativePermutationLineProduct {r : ℕ} (e : Equiv.Perm (Fin r))
      (q : Fin r → Matrix.symplecticGroup (Fin 1) ℂ) :
      endQuaternionSymplecticHom r (endQuaternionPermutation e) *
          symplecticLineProduct (Fin r) ℂ q =
        symplecticLineProduct (Fin r) ℂ (fun j ↦ q (e.symm j)) *
          endQuaternionSymplecticHom r (endQuaternionPermutation e) := by
    apply Subtype.ext
    have he (z : Fin r ⊕ Fin r → ℂ) (j : Fin r ⊕ Fin r) :
        (endQuaternionMatrix r (endQuaternionPermutation e)).mulVec
            ((symplecticLineProduct (Fin r) ℂ q).val.mulVec z) j =
          (symplecticLineProduct (Fin r) ℂ (fun i ↦ q (e.symm i))).val.mulVec
            ((endQuaternionMatrix r (endQuaternionPermutation e)).mulVec z) j := by
      cases j <;> simp [hNativePermutationMatrix, hLineProductValue]
    change endQuaternionMatrix r (endQuaternionPermutation e) *
        (symplecticLineProduct (Fin r) ℂ q).val =
      (symplecticLineProduct (Fin r) ℂ (fun j ↦ q (e.symm j))).val *
        endQuaternionMatrix r (endQuaternionPermutation e)
    ext u v
    have h := he (Pi.single v (1 : ℂ)) u
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
    simpa only [Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply] using h
  have hNativePermutationSignMatrix {r : ℕ} (e : Equiv.Perm (Fin r)) :
      endQuaternionMatrix r (endQuaternionPermutation e) * symplecticSignMatrix (Fin r) ℂ =
        symplecticSignMatrix (Fin r) ℂ * endQuaternionMatrix r (endQuaternionPermutation e) := by
    have he (z : Fin r ⊕ Fin r → ℂ) (j : Fin r ⊕ Fin r) :
        (endQuaternionMatrix r (endQuaternionPermutation e)).mulVec
            ((symplecticSignMatrix (Fin r) ℂ).mulVec z) j =
          (symplecticSignMatrix (Fin r) ℂ).mulVec
            ((endQuaternionMatrix r (endQuaternionPermutation e)).mulVec z) j := by
      cases j <;> simp [hNativePermutationMatrix, symplecticSignMatrix, Matrix.fromBlocks_mulVec,
        Matrix.neg_mulVec, -Matrix.mulVec_mulVec]
    ext u v
    have h := he (Pi.single v (1 : ℂ)) u
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
    simpa only [Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply] using h
  have hNativePermutationTwistedLineProduct {r : ℕ} (e : Equiv.Perm (Fin r))
      (q : Fin r → Matrix.symplecticGroup (Fin 1) ℂ) :
      endQuaternionMatrix r (endQuaternionPermutation e) *
          (symplecticSignConjugation (Fin r) ℂ (symplecticLineProduct (Fin r) ℂ q)).val =
        (symplecticSignConjugation (Fin r) ℂ
          (symplecticLineProduct (Fin r) ℂ (fun j ↦ q (e.symm j)))).val *
          endQuaternionMatrix r (endQuaternionPermutation e) := by
    let A := endQuaternionMatrix r (endQuaternionPermutation e)
    let D := symplecticSignMatrix (Fin r) ℂ
    let M := (symplecticLineProduct (Fin r) ℂ q).val
    let M' := (symplecticLineProduct (Fin r) ℂ (fun j ↦ q (e.symm j))).val
    have hD : A * D = D * A := hNativePermutationSignMatrix e
    have hM : A * M = M' * A := congrArg Subtype.val (hNativePermutationLineProduct e q)
    change A * (D * M * D) = (D * M' * D) * A
    calc
      A * (D * M * D) = (A * D) * M * D := by noncomm_ring
      _ = (D * A) * M * D := by rw [hD]
      _ = D * (A * M) * D := by noncomm_ring
      _ = D * (M' * A) * D := by rw [hM]
      _ = (D * M') * (A * D) := by noncomm_ring
      _ = (D * M') * (D * A) := by rw [hD]
      _ = (D * M' * D) * A := by noncomm_ring
  let positiveChamberPermutation (a : QuaternionicOrdinaryChamber s) :
      Equiv.Perm (Fin (s + m)) :=
    let e : Fin s ⊕ Fin m ≃ Fin (s + m) := finSumFinEquiv
    (e.symm.trans (Equiv.sumCongr a.1 (Equiv.refl (Fin m)))).trans e
  have hPositiveChamberPermutationLine (a : QuaternionicOrdinaryChamber s) (i : Fin s) :
      positiveChamberPermutation a (i.castAdd m) = (a.1 i).castAdd m := by
    simp [positiveChamberPermutation]
  have hPositiveChamberPermutationResidual (a : QuaternionicOrdinaryChamber s) (i : Fin m) :
      positiveChamberPermutation a (i.natAdd s) = i.natAdd s := by
    simp [positiveChamberPermutation]
  let chamberPositiveElement (a : QuaternionicOrdinaryChamber s) :=
    endQuaternionPermutation (positiveChamberPermutation a)
  have hChamberPositiveAssembly (a : QuaternionicOrdinaryChamber s) :
      endQuaternionSymplecticHom (s + m) (chamberPositiveElement a) =
        symplecticReindex (S := ℂ) finSumFinEquiv
          (symplecticDirectSum (endQuaternionSymplecticHom s (endQuaternionPermutation a.1),
            (1 : Matrix.symplecticGroup (Fin m) ℂ))) := by
    apply Subtype.ext
    change endQuaternionMatrix (s + m) (endQuaternionPermutation (positiveChamberPermutation a)) =
      symplecticCoordinateReindex (S := ℂ) finSumFinEquiv
        ((quaternionicCompactBlockCoordinatesRing (Fin s) (Fin m) ℂ).symm
          (Matrix.fromBlocks (endQuaternionMatrix s (endQuaternionPermutation a.1)) 0 0 1))
    have hdisj (i : Fin s) (j : Fin m) : i.castAdd m ≠ j.natAdd s :=
      fun h ↦ Sum.inl_ne_inr ((finSumFinEquiv : Fin s ⊕ Fin m ≃ Fin (s + m)).injective
        (show finSumFinEquiv (Sum.inl i) = finSumFinEquiv (Sum.inr j) from h))
    have hdisj' (j : Fin m) (i : Fin s) : j.natAdd s ≠ i.castAdd m := (hdisj i j).symm
    ext (u | u) (v | v)
    all_goals
      obtain ⟨u, rfl⟩ := (finSumFinEquiv : Fin s ⊕ Fin m ≃ Fin (s + m)).surjective u
      obtain ⟨v, rfl⟩ := (finSumFinEquiv : Fin s ⊕ Fin m ≃ Fin (s + m)).surjective v
      cases u <;> cases v <;>
        simp [hNativePermutationEntry, symplecticCoordinateReindex,
          quaternionicCompactBlockCoordinatesRing, Matrix.symm_reindexAlgEquiv,
          Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.fromBlocks,
          Matrix.one_apply, Pi.single_apply, positiveChamberPermutation, hdisj, hdisj'] <;> omega
  have hChamberPositiveProduct (a : QuaternionicOrdinaryChamber s)
      (q : (Fin s → Matrix.symplecticGroup (Fin 1) ℂ) × Matrix.symplecticGroup (Fin m) ℂ) :
      endQuaternionSymplecticHom (s + m) (chamberPositiveElement a) *
          (quaternionicOrdinaryCompactProductHom s m ℂ q).1 =
        (quaternionicOrdinaryCompactProductHom s m ℂ
          (fun j ↦ q.1 (a.1.symm j), q.2)).1 *
          endQuaternionSymplecticHom (s + m) (chamberPositiveElement a) := by
    rw [hChamberPositiveAssembly, quaternionicOrdinaryCompactProductHom_left,
      quaternionicOrdinaryCompactProductHom_left]
    let R := (symplecticReindex (S := ℂ) (finSumFinEquiv : Fin s ⊕ Fin m ≃ Fin (s + m))).toMonoidHom
    let D := symplecticDirectSum (I := Fin s) (J := Fin m) (S := ℂ)
    change R (D (endQuaternionSymplecticHom s (endQuaternionPermutation a.1), 1)) *
        R (D (symplecticLineProduct (Fin s) ℂ q.1, q.2)) =
      R (D (symplecticLineProduct (Fin s) ℂ (fun j ↦ q.1 (a.1.symm j)), q.2)) *
        R (D (endQuaternionSymplecticHom s (endQuaternionPermutation a.1), 1))
    rw [← R.map_mul, ← R.map_mul]
    apply congrArg R
    rw [← D.map_mul, ← D.map_mul]
    apply congrArg D
    apply Prod.ext
    · exact hNativePermutationLineProduct a.1 q.1
    · simp
  let chamberNegativeElement (a : QuaternionicOrdinaryChamber s) :=
    endQuaternionPermutation a.1
  have hChamberNegativeProduct (a : QuaternionicOrdinaryChamber s)
      (q : (Fin s → Matrix.symplecticGroup (Fin 1) ℂ) × Matrix.symplecticGroup (Fin m) ℂ) :
      endQuaternionSymplecticHom s (chamberNegativeElement a) *
          (quaternionicOrdinaryCompactProductHom s m ℂ q).2 =
        (quaternionicOrdinaryCompactProductHom s m ℂ
          (fun j ↦ q.1 (a.1.symm j), q.2)).2 *
          endQuaternionSymplecticHom s (chamberNegativeElement a) := by
    rw [quaternionicOrdinaryCompactProductHom_right, quaternionicOrdinaryCompactProductHom_right]
    apply Subtype.ext
    exact hNativePermutationTwistedLineProduct a.1 q.1
  let complexMatrixPoint :
      (Matrix.symplecticGroup (Fin (s + m)) ℂ × Matrix.symplecticGroup (Fin s) ℂ) →*
        WithConv (globalCoordinates →ₐ[ℂ] ℂ) :=
    productPointHom R[s + m] R[s]
      (quaternionicCompactSymplecticPointEquiv (s + m)).symm.toMonoidHom
      (quaternionicCompactSymplecticPointEquiv s).symm.toMonoidHom
  have hComplexMatrixPoint (A : Matrix.symplecticGroup (Fin (s + m)) ℂ)
      (B : Matrix.symplecticGroup (Fin s) ℂ) :
      complexMatrixPoint (A, B) =
        WithConv.toConv (quaternionicCompactProductComplexEval (s + m) s A B) := by
    apply (productPointEquiv R[s + m] R[s]).injective
    have hp := productPointHom_equiv R[s + m] R[s]
      (quaternionicCompactSymplecticPointEquiv (s + m)).symm.toMonoidHom
      (quaternionicCompactSymplecticPointEquiv s).symm.toMonoidHom A B
    change productPointEquiv R[s + m] R[s] (complexMatrixPoint (A, B)) = _ at hp
    rw [hp]
    apply Prod.ext
    · apply WithConv.ext
      change ((quaternionicCompactSymplecticPointEquiv (s + m)).symm A).ofConv =
        (quaternionicCompactProductComplexEval (s + m) s A B).comp
          (productCoordinateInl R[s + m] R[s]).toAlgHom
      rw [quaternionicCompactSymplecticPointEquiv_symm]
      exact (quaternionicCompactProductComplexEval_left (s + m) s A B).symm
    · apply WithConv.ext
      change ((quaternionicCompactSymplecticPointEquiv s).symm B).ofConv =
        (quaternionicCompactProductComplexEval (s + m) s A B).comp
          (productCoordinateInr R[s + m] R[s]).toAlgHom
      rw [quaternionicCompactSymplecticPointEquiv_symm]
      exact (quaternionicCompactProductComplexEval_right (s + m) s A B).symm
  obtain ⟨lowestNegativeType, hLowestNegativeType, lowestNegativeCoordinates,
      hLowestNegativeCoordinates⟩ :=
    originalQuaternionic_zero_left_factor_of_pos (s + m) n (by dsimp [s]; omega) δ lam hδ
  have hLowestNegativeSymplecticCoordinates
      (A : Matrix.symplecticGroup (Fin (s + m)) ℂ)
      (B : Matrix.symplecticGroup (Fin s) ℂ) (v : Fin δ.dim → ℂ) :
      lowestNegativeCoordinates ((pointRepresentation δ.action) (complexMatrixPoint (A, B)) v) =
        quaternionicCompactSymplecticRepresentation s lowestNegativeType.action B
          (lowestNegativeCoordinates v) := by
    have h := hLowestNegativeCoordinates (complexMatrixPoint (A, B)).ofConv v
    have hr : (complexMatrixPoint (A, B)).ofConv.comp
          (productCoordinateInr R[s + m] R[s]).toAlgHom = quaternionicCompactComplexEval s B := by
      rw [hComplexMatrixPoint]
      exact quaternionicCompactProductComplexEval_right (s + m) s A B
    rw [hr] at h
    rw [quaternionicCompactSymplecticRepresentation_apply]
    exact h
  have hLowestPositiveCompactFixed (A : Matrix.symplecticGroup (Fin (s + m)) ℂ)
      (v : Fin δ.dim → ℂ) :
      (pointRepresentation δ.action) (complexMatrixPoint (A, 1)) v = v := by
    apply lowestNegativeCoordinates.injective
    exact (hLowestNegativeSymplecticCoordinates A 1 v).trans
      (LinearMap.congr_fun (map_one
        (quaternionicCompactSymplecticRepresentation s lowestNegativeType.action))
        (lowestNegativeCoordinates v))
  have hLowestNegativeDifferential
      (Z : AlgebraicGroupLieAlgebra ℂ globalCoordinates) (v : Fin δ.dim → ℂ) :
      letI := δ.action
      lowestNegativeCoordinates
          (TauCeti.Comodule.coactComponent (tangentFunctional globalCoordinates Z) v) =
        quaternionicCompactMatrixAction s lowestNegativeType.action
          ((quaternionicCompactProductDefiningLieEquiv (s + m) s) Z).2
          (lowestNegativeCoordinates v) := by
    let r := productCoordinateInr R[s + m] R[s]
    let c := corestrictRationalComodule (C := ℂ ⊗[ℝ] R[s]) (D := globalCoordinates)
      r.toCoalgHom lowestNegativeType.action
    letI := δ.action
    letI := c
    let f : TauCeti.Comodule.Hom ℂ globalCoordinates
        (Fin δ.dim → ℂ) (Fin lowestNegativeType.dim → ℂ) :=
      ⟨lowestNegativeCoordinates.toLinearMap,
       colinear_of_algebraicPoints
         (quaternionicCompactProductAlgebraicPointsSeparate (s + m) s)
         (c := δ.action) (d := c) lowestNegativeCoordinates.toLinearMap
         (fun p w ↦ (hLowestNegativeCoordinates p w).trans
           (SectionFour.pairCoordinate_corestrict_atPoint r lowestNegativeType.action p
             (lowestNegativeCoordinates w)).symm)⟩
    have hn := ClassicalFPP.RationalComodule.differential_natural Z f v
    have hc := corestrict_coactComponent (C := ℂ ⊗[ℝ] R[s]) (D := globalCoordinates)
      (M := Fin lowestNegativeType.dim → ℂ) r.toCoalgHom lowestNegativeType.action
      (tangentFunctional globalCoordinates Z) (f v)
    let E := quaternionicCompactDefiningLieEquiv s
    have ht := coordinateTangentMap_functional (A := ℂ ⊗[ℝ] R[s]) (B := globalCoordinates) r Z
    have he := E.symm_apply_apply (coordinateTangentMap
      (A := ℂ ⊗[ℝ] R[s]) (B := globalCoordinates) r Z)
    letI := lowestNegativeType.action
    have hd := congrArg (fun l : (ℂ ⊗[ℝ] R[s]) →ₗ[ℂ] ℂ ↦
      TauCeti.Comodule.coactComponent l (f v))
      (ht.symm.trans (congrArg (tangentFunctional (ℂ ⊗[ℝ] R[s])) he.symm))
    exact hn.symm.trans (hc.trans hd)
  have hLowestPositiveDifferential
      (Z : AlgebraicGroupLieAlgebra ℂ globalCoordinates)
      (hZ : ((quaternionicCompactProductDefiningLieEquiv (s + m) s) Z).2 = 0)
      (v : Fin δ.dim → ℂ) :
      letI := δ.action
      TauCeti.Comodule.coactComponent (tangentFunctional globalCoordinates Z) v = 0 := by
    letI := δ.action
    apply lowestNegativeCoordinates.injective
    rw [hLowestNegativeDifferential, hZ, map_zero, LinearMap.zero_apply, map_zero]
  let chamberCompactReordering (a : QuaternionicOrdinaryChamber s) :
      WithConv (globalCoordinates →ₐ[ℂ] ℂ) :=
    WithConv.toConv (quaternionicCompactProductComplexEval (s + m) s
      (endQuaternionSymplecticHom (s + m) (chamberPositiveElement a))
      (endQuaternionSymplecticHom s (chamberNegativeElement a)))
  have hFirstEndCompactReordering (a : QuaternionicOrdinaryChamber s) :
      chamberCompactReordering (quaternionicFirstEndChamber s a) = chamberCompactReordering a := rfl
  have hChamberCompactReorderingPositive (a : QuaternionicOrdinaryChamber s) :
      quaternionicCompactLeftPoint (s + m) s (chamberCompactReordering a).ofConv =
        endQuaternionSymplecticHom (s + m) (chamberPositiveElement a) := by
    apply Subtype.ext
    exact quaternionicCompactLeftPoint_eval (s + m) s _ _
  have hChamberCompactReorderingNegative (a : QuaternionicOrdinaryChamber s) :
      quaternionicCompactRightPoint (s + m) s (chamberCompactReordering a).ofConv =
        endQuaternionSymplecticHom s (chamberNegativeElement a) := by
    apply Subtype.ext
    exact quaternionicCompactRightPoint_eval (s + m) s _ _
  let inducingCompactPoint := complexMatrixPoint.comp (quaternionicOrdinaryCompactProductHom s m ℂ)
  have hInducingCompactPoint
      (q : (Fin s → Matrix.symplecticGroup (Fin 1) ℂ) × Matrix.symplecticGroup (Fin m) ℂ) :
      (inducingCompactPoint q).ofConv =
        (quaternionicOrdinaryCompactProductEval s m (quaternionicResidualRegularParameters s) q).comp
          (quaternionicLieCentralizerRestriction (s + m) s
            ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m
              (quaternionicResidualRegularParameters s))).hom.toAlgHom := by
    change (complexMatrixPoint (quaternionicOrdinaryCompactProductHom s m ℂ q)).ofConv = _
    rw [hComplexMatrixPoint]
    exact (quaternionicOrdinaryCompactProductEval_comp_restriction s m q).symm
  have hChamberCompactReorderingProduct (a : QuaternionicOrdinaryChamber s)
      (q : (Fin s → Matrix.symplecticGroup (Fin 1) ℂ) × Matrix.symplecticGroup (Fin m) ℂ) :
      chamberCompactReordering a * inducingCompactPoint q =
        inducingCompactPoint (fun j ↦ q.1 (a.1.symm j), q.2) * chamberCompactReordering a := by
    have ha : chamberCompactReordering a = complexMatrixPoint
        (endQuaternionSymplecticHom (s + m) (chamberPositiveElement a),
          endQuaternionSymplecticHom s (chamberNegativeElement a)) :=
      (hComplexMatrixPoint _ _).symm
    rw [ha]
    change complexMatrixPoint _ * complexMatrixPoint _ = complexMatrixPoint _ * complexMatrixPoint _
    rw [← complexMatrixPoint.map_mul, ← complexMatrixPoint.map_mul]
    apply congrArg complexMatrixPoint
    apply Prod.ext
    · exact hChamberPositiveProduct a q
    · exact hChamberNegativeProduct a q
  -- Reorder the compact inducing coefficient by the permutation part of the chamber
  -- on the original compact module with its prescribed highest weight.
  let compactChamberFrobeniusMap («η» : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
      (a : QuaternionicOrdinaryChamber s) :
      letI := «η».action
      letI := (chamberFamily t.val a).coaction
      TauCeti.Comodule.Hom ℂ globalCoordinates (Fin «η».dim → ℂ) (chamberFamily t.val a).V →
        (Fin «η».dim → ℂ) →ₗ[ℂ] (⨂[ℂ] j : Fin s, Sym[ℂ]^(lam j) (ℂ × ℂ)) :=
    letI := «η».action
    letI := (chamberFamily t.val a).coaction
    fun f ↦ (quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a).comp
      (f.toLinearMap.comp ((pointRepresentation «η».action) (chamberCompactReordering a)))
  have hCompactChamberFrobeniusNonzero («η» : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
      (a : QuaternionicOrdinaryChamber s) :
      letI := «η».action
      letI := (chamberFamily t.val a).coaction
      ∀ f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin «η».dim → ℂ) (chamberFamily t.val a).V,
        f ≠ 0 → compactChamberFrobeniusMap «η» a f ≠ 0 := by
    letI := «η».action
    letI := (chamberFamily t.val a).coaction
    intro f hf hzero
    refine hf (hChamberEvaluationInjective t a «η».action f 0 (fun z ↦ ?_))
    let ρ := pointRepresentation «η».action
    let g := chamberCompactReordering a
    let ev := quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a
    have hround : ρ g (ρ g⁻¹ z) = z :=
      LinearMap.congr_fun ((ρ.map_mul g g⁻¹).symm.trans
        ((congrArg ρ (mul_inv_cancel g)).trans ρ.map_one)) z
    have he := LinearMap.congr_fun hzero (ρ g⁻¹ z)
    exact (congrArg (fun w ↦ ev (f w)) hround.symm).trans (he.trans (map_zero ev).symm)
  have hCompactChamberFrobeniusProduct («η» : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
      (a : QuaternionicOrdinaryChamber s) :
      letI := «η».action
      letI := (chamberFamily t.val a).coaction
      ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin «η».dim → ℂ) (chamberFamily t.val a).V)
        (q : (Fin s → Matrix.symplecticGroup (Fin 1) ℂ) × Matrix.symplecticGroup (Fin m) ℂ)
        (v : Fin «η».dim → ℂ),
        compactChamberFrobeniusMap «η» a f ((pointRepresentation «η».action) (inducingCompactPoint q) v) =
          PiTensorProduct.map (fun j ↦ symmetricPowerLinearMap
            (symplecticLinePairAction (q.1 j).val) (lam j)) (compactChamberFrobeniusMap «η» a f v) := by
    letI := «η».action
    letI := (chamberFamily t.val a).coaction
    intro f q v
    let degrees := quaternionicChamberDegrees a lam
    let N := quaternionicResidualOrdinaryNormalizedData s m (quaternionicResidualRegularParameters s)
    let χ := quaternionicResidualOrdinaryStandardParameters s m degrees
      (quaternionicChamberExponents a (F.exponentsAt t.val))
    let Z := quaternionicResidualOrdinarySymmetricCoefficient s m degrees
    let ev := N.parameterEvaluation (originalQuaternionicSymplecticCartanPair (s + m) s).preservesBracket χ Z
    let C := quaternionicResidualOrdinaryFullCoefficientCoordinates s m degrees
    let E := (PiTensorProduct.reindex ℂ (fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)) a.1).symm
    let q' := (fun j ↦ q.1 (a.1.symm j), q.2)
    let w := (pointRepresentation «η».action) (chamberCompactReordering a) v
    have hsource : (pointRepresentation «η».action) (chamberCompactReordering a)
          ((pointRepresentation «η».action) (inducingCompactPoint q) v) =
        (pointRepresentation «η».action) (inducingCompactPoint q') w := by
      change _ = (pointRepresentation «η».action) (inducingCompactPoint q')
        ((pointRepresentation «η».action) (chamberCompactReordering a) v)
      rw [← Module.End.mul_apply, ← map_mul, hChamberCompactReorderingProduct,
        map_mul, Module.End.mul_apply]
    have hnatural := (atPoint_natural (B := globalCoordinates)
      (V := Fin «η».dim → ℂ) (W := (chamberFamily t.val a).V)
      (c := «η».action) (d := (chamberFamily t.val a).coaction)
      (inducingCompactPoint q').ofConv f.toLinearMap f.map_coact w).symm
    have hpoint : (inducingCompactPoint q').ofConv =
        (quaternionicOrdinaryCompactProductEval s m (quaternionicResidualRegularParameters s) q').comp
          N.parabolicData.compact.coordinate.toAlgHom := by
      simpa only [N, quaternionicResidualOrdinaryNormalizedData_compact_coordinate] using
        hInducingCompactPoint q'
    have heval := N.parameterEvaluation_atPoint
      (originalQuaternionicSymplecticCartanPair (s + m) s).preservesBracket χ Z
      (quaternionicResidualOrdinaryStandardParameters_value s m degrees
        (quaternionicChamberExponents a (F.exponentsAt t.val)))
      (quaternionicOrdinaryCompactProductEval s m (quaternionicResidualRegularParameters s) q') (f w)
    have hp := congrArg (fun p ↦ atPoint p (chamberFamily t.val a).coaction (f w)) hpoint
    have hw := (congrArg f.toLinearMap hsource).trans (hnatural.trans hp)
    have hf := (congrArg ev hw).trans heval.symm
    have hc := (congrArg C hf).trans (hFullCoefficientProduct degrees q' (ev (f w)))
    exact (congrArg E hc).trans (hTensorProductReindex a q.1 (C (ev (f w))))
  have hLowestChamberFrobeniusNegativeProduct
      (a : QuaternionicOrdinaryChamber s) :
      letI := δ.action
      letI := (chamberFamily t.val a).coaction
      ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V)
        (q : Fin s → Matrix.symplecticGroup (Fin 1) ℂ) (v : Fin δ.dim → ℂ),
        compactChamberFrobeniusMap δ a f
            ((pointRepresentation δ.action) (complexMatrixPoint
              (1, symplecticSignConjugation (Fin s) ℂ (symplecticLineProduct (Fin s) ℂ q))) v) =
          PiTensorProduct.map (fun j ↦ symmetricPowerLinearMap
            (symplecticLinePairAction (q j).val) (lam j))
              (compactChamberFrobeniusMap δ a f v) := by
    letI := δ.action
    letI := (chamberFamily t.val a).coaction
    intro f q v
    let g := quaternionicOrdinaryCompactProductHom s m ℂ (q, 1)
    have hpoint : complexMatrixPoint g =
        complexMatrixPoint (g.1, 1) * complexMatrixPoint (1, g.2) := by
      rw [← map_mul]
      apply congrArg complexMatrixPoint
      exact Prod.ext (by simp) (by simp)
    have hsource : (pointRepresentation δ.action) (inducingCompactPoint (q, 1)) v =
        (pointRepresentation δ.action) (complexMatrixPoint
          (1, symplecticSignConjugation (Fin s) ℂ (symplecticLineProduct (Fin s) ℂ q))) v := by
      change (pointRepresentation δ.action) (complexMatrixPoint g) v = _
      rw [hpoint, map_mul, Module.End.mul_apply, hLowestPositiveCompactFixed]
      change (pointRepresentation δ.action)
          (complexMatrixPoint (1, (quaternionicOrdinaryCompactProductHom s m ℂ (q, 1)).2)) v = _
      rw [quaternionicOrdinaryCompactProductHom_right]
    have h := hCompactChamberFrobeniusProduct δ a f (q, 1) v
    rw [hsource] at h
    exact h
  let lowestNegativeSymplectic :=
    quaternionicCompactSymplecticRepresentation s lowestNegativeType.action
  let lowestNegativeQuarterTurn := symplecticSignConjugatingElement (Fin s)
  let lowestUntwistedFrobenius (a : QuaternionicOrdinaryChamber s) :
      letI := δ.action
      letI := (chamberFamily t.val a).coaction
      TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V →
        (Fin lowestNegativeType.dim → ℂ) →ₗ[ℂ]
          (⨂[ℂ] j : Fin s, Sym[ℂ]^(lam j) (ℂ × ℂ)) :=
    fun f ↦ (compactChamberFrobeniusMap δ a f).comp
      (lowestNegativeCoordinates.symm.toLinearMap.comp
        (lowestNegativeSymplectic lowestNegativeQuarterTurn))
  have hLowestUntwistedFrobeniusProduct (a : QuaternionicOrdinaryChamber s) :
      letI := δ.action
      letI := (chamberFamily t.val a).coaction
      ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V)
        (q : Fin s → Matrix.symplecticGroup (Fin 1) ℂ) (v : Fin lowestNegativeType.dim → ℂ),
        lowestUntwistedFrobenius a f
            (lowestNegativeSymplectic (symplecticLineProduct (Fin s) ℂ q) v) =
          PiTensorProduct.map (fun j ↦ symmetricPowerLinearMap
            (symplecticLinePairAction (q j).val) (lam j)) (lowestUntwistedFrobenius a f v) := by
    letI := δ.action
    letI := (chamberFamily t.val a).coaction
    intro f q v
    let L := symplecticLineProduct (Fin s) ℂ q
    let Q := lowestNegativeQuarterTurn
    let L' := symplecticSignConjugation (Fin s) ℂ L
    have hss : symplecticSignConjugation (Fin s) ℂ L' = L :=
      (symplecticSignConjugation (Fin s) ℂ).symm_apply_apply L
    have hQ : Q * L = L' * Q := by
      simpa only [hss] using symplecticSignConjugatingElement_mul (Fin s) L'
    have hturn : lowestNegativeSymplectic Q (lowestNegativeSymplectic L v) =
        lowestNegativeSymplectic L' (lowestNegativeSymplectic Q v) := by
      calc
        _ = lowestNegativeSymplectic (Q * L) v :=
          (LinearMap.congr_fun (lowestNegativeSymplectic.map_mul Q L) v).symm
        _ = lowestNegativeSymplectic (L' * Q) v := congrArg (fun k ↦ lowestNegativeSymplectic k v) hQ
        _ = _ := LinearMap.congr_fun (lowestNegativeSymplectic.map_mul L' Q) v
    have hsource : lowestNegativeCoordinates.symm
          (lowestNegativeSymplectic L' (lowestNegativeSymplectic Q v)) =
        (pointRepresentation δ.action) (complexMatrixPoint (1, L'))
          (lowestNegativeCoordinates.symm (lowestNegativeSymplectic Q v)) := by
      apply lowestNegativeCoordinates.injective
      rw [lowestNegativeCoordinates.apply_symm_apply, hLowestNegativeSymplecticCoordinates,
        lowestNegativeCoordinates.apply_symm_apply]
    change compactChamberFrobeniusMap δ a f
        (lowestNegativeCoordinates.symm (lowestNegativeSymplectic Q (lowestNegativeSymplectic L v))) = _
    rw [hturn, hsource]
    exact hLowestChamberFrobeniusNegativeProduct a f q
      (lowestNegativeCoordinates.symm (lowestNegativeSymplectic Q v))
  have hLowestUntwistedFrobeniusLineColinear
      (a : QuaternionicOrdinaryChamber s) :
      letI := δ.action
      letI := (chamberFamily t.val a).coaction
      ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V)
        (i : Fin s),
        ((lowestUntwistedFrobenius a f).rTensor
            (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 1)).comp
            (corestrictRationalComodule (quaternionicCompactLineRestriction s i).toCoalgHom
              lowestNegativeType.action).coact =
          (quaternionicSymmetricTensorFactorComodule lam i).coact.comp
            (lowestUntwistedFrobenius a f) := by
    letI := δ.action
    letI := (chamberFamily t.val a).coaction
    intro f i
    let B := ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 1
    let r := quaternionicCompactLineRestriction s i
    let c := corestrictRationalComodule (C := ℂ ⊗[ℝ] R[s]) (D := B)
      r.toCoalgHom lowestNegativeType.action
    let Φ := lowestUntwistedFrobenius a f
    refine colinear_of_algebraicPoints (quaternionicCompactAlgebraicPointsSeparate 1)
      (c := c) (d := quaternionicSymmetricTensorFactorComodule lam i) Φ ?_
    intro p v
    let g := quaternionicCompactSymplecticPointEquiv 1 (WithConv.toConv p)
    have hp : quaternionicCompactComplexEval 1 g = p := by
      have he := (quaternionicCompactSymplecticPointEquiv 1).symm_apply_apply (WithConv.toConv p)
      rw [quaternionicCompactSymplecticPointEquiv_symm] at he
      exact congrArg WithConv.ofConv he
    rw [← hp]
    have hs : atPoint (quaternionicCompactComplexEval 1 g) c v =
        lowestNegativeSymplectic (symplecticLineInclusion (Fin s) ℂ i g) v := by
      have h := SectionFour.pairCoordinate_corestrict_atPoint r lowestNegativeType.action
        (quaternionicCompactComplexEval 1 g) v
      rw [quaternionicCompactLineRestriction_toAlgHom, quaternionicCompactLineCoordinate_point] at h
      rw [hp] at h ⊢
      exact h.trans (quaternionicCompactSymplecticRepresentation_apply s lowestNegativeType.action
        (symplecticLineInclusion (Fin s) ℂ i g) v).symm
    have hΦ := hLowestUntwistedFrobeniusProduct a f (Pi.mulSingle i g) v
    change Φ (lowestNegativeSymplectic (symplecticLineInclusion (Fin s) ℂ i g) v) = _ at hΦ
    exact (congrArg Φ hs).trans
      (hΦ.trans (quaternionicSymmetricTensorFactor_at_symplectic_point lam i g (Φ v)).symm)
  have hLowestUntwistedFrobeniusLineDifferential
      (a : QuaternionicOrdinaryChamber s) :
      letI := δ.action
      letI := (chamberFamily t.val a).coaction
      ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V)
        (i : Fin s) (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
        (v : Fin lowestNegativeType.dim → ℂ),
        lowestUntwistedFrobenius a f
            (quaternionicCompactMatrixAction s lowestNegativeType.action (minusculeLineLieHom i X) v) =
          quaternionicSymmetricTensorFactorLieAction lam i X (lowestUntwistedFrobenius a f v) := by
    letI := δ.action
    letI := (chamberFamily t.val a).coaction
    intro f i X v
    let B := ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 1
    let r := quaternionicCompactLineRestriction s i
    letI := corestrictRationalComodule (C := ℂ ⊗[ℝ] R[s]) (D := B) r.toCoalgHom lowestNegativeType.action
    letI := quaternionicSymmetricTensorFactorComodule lam i
    let Φ : TauCeti.Comodule.Hom ℂ B (Fin lowestNegativeType.dim → ℂ)
        (⨂[ℂ] j : Fin s, Sym[ℂ]^(lam j) (ℂ × ℂ)) :=
      { lowestUntwistedFrobenius a f with
        map_coact := hLowestUntwistedFrobeniusLineColinear a f i }
    have hD : coordinateTangentMap r (quaternionicCompactLineTangentHom X) =
        (quaternionicCompactDefiningLieEquiv s).symm (minusculeLineLieHom i X) := by
      let E := quaternionicCompactDefiningLieEquiv s
      exact (E.symm_apply_apply _).symm.trans
        (congrArg E.symm (quaternionicCompactLineRestriction_tangent s i X))
    have hc := corestrict_coactComponent (C := ℂ ⊗[ℝ] R[s]) (D := B)
      r.toCoalgHom lowestNegativeType.action (tangentFunctional B (quaternionicCompactLineTangentHom X)) v
    have ht := coordinateTangentMap_functional (A := ℂ ⊗[ℝ] R[s]) (B := B)
      r (quaternionicCompactLineTangentHom X)
    have hs := hc.trans (congrArg (fun l : (ℂ ⊗[ℝ] R[s]) →ₗ[ℂ] ℂ ↦
      LinearMap.tensorComponent l (lowestNegativeType.action.coact v))
      (ht.symm.trans (congrArg (tangentFunctional (ℂ ⊗[ℝ] R[s])) hD)))
    have hn := differential_natural (quaternionicCompactLineTangentHom X) Φ v
    change quaternionicSymmetricTensorFactorLieAction lam i X (Φ v) =
      Φ (TauCeti.Comodule.coactComponent
        (tangentFunctional B (quaternionicCompactLineTangentHom X)) v) at hn
    exact (congrArg Φ.toLinearMap hs).symm.trans hn.symm
  have hOriginalChamberFrobeniusAll («η» : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
      (a : QuaternionicOrdinaryChamber s) :
      letI := «η».action
      letI := (chamberFamily t.val a).coaction
      ∀ f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin «η».dim → ℂ) (chamberFamily t.val a).V,
        let B := quaternionicResidualOrdinaryCompactCoordinates s m (quaternionicResidualRegularParameters s)
        letI : CommRing B := inferInstance
        letI : Algebra ℂ B := inferInstance
        letI : Module ℂ B := Algebra.toModule
        letI : HopfAlgebra ℂ B := inferInstance
        let r := (quaternionicLieCentralizerRestriction (s + m) s
          ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m
            (quaternionicResidualRegularParameters s))).hom
        letI : TauCeti.Comodule ℂ B (Fin «η».dim → ℂ) := corestrictRationalComodule r.toCoalgHom «η».action
        letI := (quaternionicResidualOrdinarySymmetricCoefficient s m lam).coaction
        ∃ φ : TauCeti.Comodule.Hom ℂ B (Fin «η».dim → ℂ)
            (quaternionicResidualOrdinarySymmetricCoefficient s m lam).V,
          (∀ v, quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam (φ v) =
            compactChamberFrobeniusMap «η» a f v) ∧ (f ≠ 0 → φ ≠ 0) := by
    letI := «η».action
    letI := (chamberFamily t.val a).coaction
    intro f
    let B := quaternionicResidualOrdinaryCompactCoordinates s m (quaternionicResidualRegularParameters s)
    letI : CommRing B := inferInstance
    letI : Algebra ℂ B := inferInstance
    letI : Module ℂ B := Algebra.toModule
    letI : HopfAlgebra ℂ B := inferInstance
    let r := (quaternionicLieCentralizerRestriction (s + m) s
      ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m
        (quaternionicResidualRegularParameters s))).hom
    let c := corestrictRationalComodule (C := globalCoordinates) (D := B) r.toCoalgHom «η».action
    let Z := quaternionicResidualOrdinarySymmetricCoefficient s m lam
    let C := quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam
    let F₀ := C.symm.toLinearMap.comp (compactChamberFrobeniusMap «η» a f)
    have hcolinear : (F₀.rTensor B).comp c.coact = Z.coaction.coact.comp F₀ := by
      apply (quaternionicResidualOrdinaryCompact_colinear_iff_product s m c Z.coaction F₀).mpr
      intro q v
      have hsource : atPoint (quaternionicOrdinaryCompactProductEval s m
            (quaternionicResidualRegularParameters s) q) c v =
          (pointRepresentation «η».action) (inducingCompactPoint q) v := by
        have he := SectionFour.pairCoordinate_corestrict_atPoint r «η».action
          (quaternionicOrdinaryCompactProductEval s m (quaternionicResidualRegularParameters s) q) v
        exact he.trans (congrArg (fun p ↦ atPoint p «η».action v) (hInducingCompactPoint q).symm)
      let L := compactChamberFrobeniusMap «η» a f
      let T := PiTensorProduct.map
        (fun j ↦ symmetricPowerLinearMap (symplecticLinePairAction (q.1 j).val) (lam j))
      have hCF (u : Fin «η».dim → ℂ) : C (F₀ u) = L u := C.apply_symm_apply _
      have he := (congrArg L hsource).trans (hCompactChamberFrobeniusProduct «η» a f q v)
      have ht := quaternionicResidualOrdinarySymmetricCoefficientCoordinates_atSymplecticProduct
        s m q lam (F₀ v)
      exact C.injective ((hCF _).trans (he.trans ((congrArg T (hCF v).symm).trans ht.symm)))
    letI := c
    letI := Z.coaction
    refine ⟨⟨F₀, hcolinear⟩, ?_, ?_⟩
    · intro v
      exact C.apply_symm_apply (compactChamberFrobeniusMap «η» a f v)
    · intro hf hzero
      apply hCompactChamberFrobeniusNonzero «η» a f hf
      apply LinearMap.ext
      intro v
      have he := congrArg (fun ψ : TauCeti.Comodule.Hom ℂ B (Fin «η».dim → ℂ) Z.V ↦ C (ψ v)) hzero
      exact (C.apply_symm_apply (compactChamberFrobeniusMap «η» a f v)).symm.trans
        (he.trans C.map_zero)
  have hLowestUntwistedFrobeniusHighest (a : QuaternionicOrdinaryChamber s) :
      letI := δ.action
      letI := (chamberFamily t.val a).coaction
      ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V)
        (v : Fin lowestNegativeType.dim → ℂ), f ≠ 0 → v ≠ 0 →
        (∀ j : Fin s, quaternionicCompactMatrixAction s lowestNegativeType.action
          (minusculeDiagonal (Pi.single j (1 : ℂ))).val v = (lam j : ℂ) • v) →
        ∃ c : ℂ, c ≠ 0 ∧
          lowestUntwistedFrobenius a f v = c • quaternionicResidualCoefficientHighest lam := by
    letI := δ.action
    letI := (chamberFamily t.val a).coaction
    intro f v hf hv hvWeight
    let B := quaternionicResidualOrdinaryCompactCoordinates s m (quaternionicResidualRegularParameters s)
    letI : CommRing B := inferInstance
    letI : Algebra ℂ B := inferInstance
    letI : Module ℂ B := Algebra.toModule
    letI : HopfAlgebra ℂ B := inferInstance
    let r := (quaternionicLieCentralizerRestriction (s + m) s
      ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m
        (quaternionicResidualRegularParameters s))).hom
    let d := corestrictRationalComodule (C := globalCoordinates) (D := B) r.toCoalgHom δ.action
    let Z := quaternionicResidualOrdinarySymmetricCoefficient s m lam
    let C := quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam
    let Q := lowestNegativeSymplectic lowestNegativeQuarterTurn
    let u := lowestNegativeCoordinates.symm (Q v)
    letI := d
    letI := Z.coaction
    let Φ := (hOriginalChamberFrobeniusAll δ a f).choose
    have hΦ : Φ ≠ 0 := (hOriginalChamberFrobeniusAll δ a f).choose_spec.2 hf
    have hQv : Q v ≠ 0 := by
      intro h
      apply hv
      have h' := congrArg (lowestNegativeSymplectic lowestNegativeQuarterTurn⁻¹) h
      change (lowestNegativeSymplectic lowestNegativeQuarterTurn⁻¹ * Q) v = _ at h'
      dsimp only [Q] at h'
      rw [← map_mul, inv_mul_cancel, map_one, map_zero] at h'
      exact h'
    have hu : u ≠ 0 := fun h ↦ hQv (lowestNegativeCoordinates.symm.injective
      (h.trans lowestNegativeCoordinates.symm.map_zero.symm))
    have hweight : u ∈ quaternionicResidualOrdinarySourceWeightSpace s m δ (fun i ↦ (lam i : ℤ)) := by
      apply (quaternionicResidualOrdinarySourceWeightSpace_mem_iff s m δ lowestNegativeType
        lowestNegativeCoordinates hLowestNegativeCoordinates _ _).mpr
      rw [show lowestNegativeCoordinates u = Q v from lowestNegativeCoordinates.apply_symm_apply _]
      apply (mem_quaternionicCompactDiagonalWeightSpace s lowestNegativeType.action _ _).mpr
      intro j
      let H := (minusculeDiagonal (Pi.single j (1 : ℂ))).val
      have hSign : exchangeSignLieEquiv (Fin s) H = H := by
        apply Subtype.ext
        rw [exchangeSignLieEquiv_val]
        let D := Matrix.diagonal (Pi.single j (1 : ℂ))
        change symplecticSignMatrix (Fin s) ℂ * Matrix.fromBlocks D 0 0 (-D.transpose) *
          symplecticSignMatrix (Fin s) ℂ = Matrix.fromBlocks D 0 0 (-D.transpose)
        simp only [symplecticSignMatrix, Matrix.fromBlocks_multiply, Matrix.one_mul,
          Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
          Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero]
      have h := hQuarterTurnCompactCovariance lowestNegativeType.action H v
      rw [hSign, hvWeight, map_smul] at h
      simpa only [Int.cast_natCast] using h
    have hΦu : Φ u ≠ 0 := quaternionicResidualOrdinaryHom_detects_highest s m δ lam hδ u hweight hu Φ hΦ
    let L₀ := quaternionicResidualOrdinaryHighestSpace s m lam
    have hmem : Φ u ∈ L₀ := by
      apply (Submodule.mem_iInf _).mpr
      intro z
      apply (Submodule.mem_iInf _).mpr
      intro w
      apply Module.End.mem_eigenspace_iff.mpr
      let p := quaternionicResidualOrdinaryDiagonalPoint s m z w
      have h := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp
        ((Submodule.mem_iInf _).mp hweight z) w)
      change atPoint (p.comp r.toAlgHom) δ.action u = _ at h
      have hU : atPoint p d u = (∏ i, (z i : ℂ) ^ lam i) • u := by
        rw [SectionFour.pairCoordinate_corestrict_atPoint]
        simpa only [Units.val_zpow_eq_zpow_val, zpow_natCast, Units.val_pow_eq_pow_val] using h
      exact (atPoint_natural (c := d) (d := Z.coaction) p Φ.toLinearMap Φ.map_coact u).trans
        ((congrArg Φ.toLinearMap hU).trans (map_smul _ _ _))
    let y := C.symm (quaternionicResidualCoefficientHighest lam)
    have hy : y ∈ L₀ := by
      apply (Submodule.mem_iInf _).mpr
      intro z
      apply (Submodule.mem_iInf _).mpr
      intro w
      exact Module.End.mem_eigenspace_iff.mpr (quaternionicResidualOrdinaryHighest_diagonal s m lam z w)
    have hy₀ : y ≠ 0 := fun h ↦ quaternionicResidualCoefficientHighest_ne_zero lam
      ((C.apply_symm_apply _).symm.trans ((congrArg C h).trans (map_zero C)))
    let y₀ : L₀ := ⟨y, hy⟩
    have hy₀' : y₀ ≠ 0 := fun h ↦ hy₀ (congrArg Subtype.val h)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' y₀ hy₀').mp
      (quaternionicResidualOrdinaryHighestSpace_finrank s m lam) ⟨Φ u, hmem⟩
    have hc' : c • y = Φ u := congrArg Subtype.val hc
    have hc₀ : c ≠ 0 := by
      intro h
      rw [h, zero_smul] at hc'
      exact hΦu hc'.symm
    refine ⟨c, hc₀, ?_⟩
    calc
      lowestUntwistedFrobenius a f v = C (Φ u) :=
        ((hOriginalChamberFrobeniusAll δ a f).choose_spec.1 u).symm
      _ = c • quaternionicResidualCoefficientHighest lam := by
        rw [← hc', map_smul]
        exact congrArg (fun z ↦ c • z) (C.apply_symm_apply _)
  let chamberFrobeniusMap := compactChamberFrobeniusMap τ
  have hOriginalChamberFrobenius := hOriginalChamberFrobeniusAll τ
  have hCompactChamberFrobeniusSmul
      («η» : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
      (a : QuaternionicOrdinaryChamber s) :
      letI := «η».action
      letI := (chamberFamily t.val a).coaction
      ∀ (c : ℂ) (f : TauCeti.Comodule.Hom ℂ globalCoordinates
        (Fin «η».dim → ℂ) (chamberFamily t.val a).V) (v : Fin «η».dim → ℂ),
        compactChamberFrobeniusMap «η» a (c • f) v =
          c • compactChamberFrobeniusMap «η» a f v := by
    letI := «η».action
    letI := (chamberFamily t.val a).coaction
    intro c f v
    change quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a
        (c • f ((pointRepresentation «η».action) (chamberCompactReordering a) v)) = _
    exact map_smul _ _ _
  have hLowestFrobeniusNormalization (a b : QuaternionicOrdinaryChamber s)
      (h : KS.regular t.val a b) :
      letI := δ.action
      letI := (chamberFamily t.val a).coaction
      letI := (chamberFamily t.val b).coaction
      let A := GKModule.toComoduleHom (GKModule.morphism_intertwines (KS.operator t.val a b h))
      ∃ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V) (c : ℂ),
        f ≠ 0 ∧ A.comp f ≠ 0 ∧ c ≠ 0 ∧
        Function.Surjective (compactChamberFrobeniusMap δ a f) ∧
        ∀ (f' : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V) v,
          compactChamberFrobeniusMap δ b (A.comp f') v =
            c • compactChamberFrobeniusMap δ a f' v := by
    letI := δ.action
    letI := (chamberFamily t.val a).coaction
    letI := (chamberFamily t.val b).coaction
    intro A
    obtain ⟨f, hAf⟩ := hRootLowestNonzero t a b h
    have hf : f ≠ 0 := by
      intro hzero
      apply hAf
      rw [hzero]
      exact TauCeti.Comodule.Hom.comp_zero _
    let g := A.comp f
    let B := quaternionicResidualOrdinaryCompactCoordinates s m (quaternionicResidualRegularParameters s)
    letI : CommRing B := inferInstance
    letI : Algebra ℂ B := inferInstance
    letI : Module ℂ B := Algebra.toModule
    letI : HopfAlgebra ℂ B := inferInstance
    let r := (quaternionicLieCentralizerRestriction (s + m) s
      ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m
        (quaternionicResidualRegularParameters s))).hom
    let d := corestrictRationalComodule (C := globalCoordinates) (D := B) r.toCoalgHom δ.action
    let Z := quaternionicResidualOrdinarySymmetricCoefficient s m lam
    let C := quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam
    letI := d
    letI := Z.coaction
    let φa : TauCeti.Comodule.Hom ℂ B (Fin δ.dim → ℂ) Z.V :=
      (hOriginalChamberFrobeniusAll δ a f).choose
    let φb : TauCeti.Comodule.Hom ℂ B (Fin δ.dim → ℂ) Z.V :=
      (hOriginalChamberFrobeniusAll δ b g).choose
    have hφa : φa ≠ 0 := (hOriginalChamberFrobeniusAll δ a f).choose_spec.2 hf
    have hφb : φb ≠ 0 := (hOriginalChamberFrobeniusAll δ b g).choose_spec.2 hAf
    letI : AddCommGroup (TauCeti.Comodule.Hom ℂ B (Fin δ.dim → ℂ) Z.V) :=
      Module.addCommMonoidToAddCommGroup ℂ
    have hdimension : Module.finrank ℂ
        (TauCeti.Comodule.Hom ℂ B (Fin δ.dim → ℂ) Z.V) = 1 :=
      quaternionicResidualOrdinaryHom_finrank_eq_one s m δ lam hδ
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' φa hφa).mp hdimension φb
    have hc₀ : c ≠ 0 := by
      intro hzero
      apply hφb
      rw [hzero, zero_smul] at hc
      exact hc.symm
    have hsurj : Function.Surjective φa :=
      quaternionicResidualOrdinarySymmetricCoefficient_hom_surjective s m lam d φa hφa
    have hchosen (v : Fin δ.dim → ℂ) : compactChamberFrobeniusMap δ b g v =
        c • compactChamberFrobeniusMap δ a f v := by
      have he : c • C (φa v) = C (φb v) := by
        calc
          c • C (φa v) = C (c • φa v) := (map_smul C c (φa v)).symm
          _ = C ((c • φa) v) := rfl
          _ = C (φb v) := congrArg
            (fun ψ : TauCeti.Comodule.Hom ℂ B (Fin δ.dim → ℂ) Z.V ↦ C (ψ v)) hc
      exact ((hOriginalChamberFrobeniusAll δ b g).choose_spec.1 v).symm.trans
        (he.symm.trans (congrArg (fun w ↦ c • w)
          ((hOriginalChamberFrobeniusAll δ a f).choose_spec.1 v)))
    refine ⟨f, c, hf, hAf, hc₀, ?_, ?_⟩
    · intro z
      obtain ⟨v, hv⟩ := hsurj (C.symm z)
      refine ⟨v, ?_⟩
      exact ((hOriginalChamberFrobeniusAll δ a f).choose_spec.1 v).symm.trans
        ((congrArg C hv).trans (C.apply_symm_apply z))
    · intro f' v
      letI : AddCommGroup (TauCeti.Comodule.Hom ℂ globalCoordinates
          (Fin δ.dim → ℂ) (chamberFamily t.val a).V) := Module.addCommMonoidToAddCommGroup ℂ
      obtain ⟨d₀, hd₀⟩ := (finrank_eq_one_iff_of_nonzero' f hf).mp
        (hChamberLowestMultiplicity t.val a) f'
      have hcomp : A.comp (d₀ • f) = d₀ • (A.comp f) := by
        ext z
        exact map_smul A d₀ (f z)
      rw [← hd₀, hcomp, hCompactChamberFrobeniusSmul, hchosen,
        hCompactChamberFrobeniusSmul, smul_smul, smul_smul, mul_comm]
  have hLowestFrobeniusNormalized (a b : QuaternionicOrdinaryChamber s)
      (h : KS.regular t.val a b) :
      letI := δ.action
      letI := (chamberFamily t.val a).coaction
      letI := (chamberFamily t.val b).coaction
      let A := GKModule.toComoduleHom (GKModule.morphism_intertwines (KS.operator t.val a b h))
      ∃ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V) (c : ℂ),
        f ≠ 0 ∧ c ≠ 0 ∧ Function.Surjective (compactChamberFrobeniusMap δ a f) ∧
        ∀ (f' : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V) v,
          compactChamberFrobeniusMap δ b ((c⁻¹ • A).comp f') v =
            compactChamberFrobeniusMap δ a f' v := by
    letI := δ.action
    letI := (chamberFamily t.val a).coaction
    letI := (chamberFamily t.val b).coaction
    intro A
    obtain ⟨f, c, hf, _, hc, hsurj, hscale⟩ := hLowestFrobeniusNormalization a b h
    refine ⟨f, c, hf, hc, hsurj, ?_⟩
    intro f' v
    have hcomp : (c⁻¹ • A).comp f' = c⁻¹ • (A.comp f') := by
      ext z
      rfl
    rw [hcomp, hCompactChamberFrobeniusSmul, hscale f' v, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  obtain ⟨detectingPositive, detectingNegative, hDetectingProduct⟩ :=
    originalQuaternionic_compactType_product_decomposition_all_ranks (s + m) s τ
  letI := detectingPositive.action
  letI := detectingNegative.action
  letI := τ.action
  letI := productRationalTensor detectingPositive.action detectingNegative.action
  obtain ⟨detectingTensor, hDetectingTensor⟩ := hDetectingProduct
  have hDetectingFactorHighest :=
    originalQuaternionic_productType_highest_equations_all_ranks (s + m) s
      detectingPositive detectingNegative τ ⟨detectingTensor, hDetectingTensor⟩ _ _ hτweight
  let detectingPositiveRow : Weight (s + m) := Pi.single (⟨0, by omega⟩ : Fin (s + m)) 1
  let detectingNegativeRow : Weight s := fun i ↦ (minusculeShift lam σ i).toNat
  have hDetectingPositiveDegree : (∑ i, detectingPositiveRow i) = 1 := by
    simp [detectingPositiveRow]
  have hDetectingNegativeCast (i : Fin s) :
      (detectingNegativeRow i : ℤ) = minusculeShift lam σ i := by
    dsimp [detectingNegativeRow]
    have h := hAdmissible.2 i
    omega
  have hDetectingNegativeComplex (i : Fin s) :
      (detectingNegativeRow i : ℂ) = (lam i : ℂ) +
        Sum.elim (fun j ↦ if i = j then 1 else 0) (fun j ↦ if i = j then -1 else 0) σ := by
    have h := congrArg (fun z : ℤ ↦ (z : ℂ)) (hDetectingNegativeCast i)
    rcases σ with j | j <;> by_cases hij : i = j <;>
      simpa [minusculeShift, hij] using h
  have hDetectingPositiveWeight :
      minusculeRowWeight (fun i ↦ (detectingPositiveRow i : ℂ)) =
        minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin (s + m))) := by
    simp [detectingPositiveRow, minusculeRowWeight, minusculeSignedWeight,
      Pi.single_apply, ite_smul]
  have hDetectingNegativeWeight :
      minusculeRowWeight (fun i ↦ (detectingNegativeRow i : ℂ)) =
        minusculeRowWeight (fun i ↦ (lam i : ℂ)) + minusculeSignedWeight σ := by
    simp only [minusculeRowWeight, hDetectingNegativeComplex, add_smul, Finset.sum_add_distrib]
    cases σ <;> simp [minusculeSignedWeight, ite_smul]
  have hDetectingPositiveHighest : OriginalCompactFactorHighest (s + m) detectingPositive
      (minusculeRowWeight (fun i ↦ (detectingPositiveRow i : ℂ))) := by
    simpa only [hDetectingPositiveWeight] using hDetectingFactorHighest.1
  have hDetectingNegativeHighest : OriginalCompactFactorHighest s detectingNegative
      (minusculeRowWeight (fun i ↦ (detectingNegativeRow i : ℂ))) := by
    simpa only [hDetectingNegativeWeight] using hDetectingFactorHighest.2
  let detectingTensorAction :
      (LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ × LieAlgebra.Symplectic.sp (Fin s) ℂ) →ₗ[ℂ]
        Module.End ℂ ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :=
    ((LinearMap.rTensorHom (Fin detectingNegative.dim → ℂ)).comp
      (quaternionicCompactMatrixAction (s + m) detectingPositive.action)).coprod
      ((LinearMap.lTensorHom (Fin detectingPositive.dim → ℂ)).comp
        (quaternionicCompactMatrixAction s detectingNegative.action))
  let originalInducingCoordinates :=
    quaternionicResidualOrdinaryCompactCoordinates s m (quaternionicResidualRegularParameters s)
  letI : CommRing originalInducingCoordinates := inferInstance
  letI : Algebra ℂ originalInducingCoordinates := inferInstance
  letI : Module ℂ originalInducingCoordinates := Algebra.toModule
  letI : HopfAlgebra ℂ originalInducingCoordinates := inferInstance
  let originalInducingRestriction := (quaternionicLieCentralizerRestriction (s + m) s
    ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m
      (quaternionicResidualRegularParameters s))).hom
  let originalInducingCoefficient := quaternionicResidualOrdinarySymmetricCoefficient s m lam
  letI : TauCeti.Comodule ℂ originalInducingCoordinates (Fin τ.dim → ℂ) :=
    corestrictRationalComodule originalInducingRestriction.toCoalgHom τ.action
  letI := originalInducingCoefficient.coaction
  let originalChamberFrobeniusMap (a : QuaternionicOrdinaryChamber s) :
      letI := (chamberFamily t.val a).coaction
      TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V →
        TauCeti.Comodule.Hom ℂ originalInducingCoordinates (Fin τ.dim → ℂ)
          originalInducingCoefficient.V :=
    fun f ↦ (hOriginalChamberFrobenius a f).choose
  let chamberTensorFrobeniusMap (a : QuaternionicOrdinaryChamber s) :
      letI := (chamberFamily t.val a).coaction
      TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V →
        ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) →ₗ[ℂ]
          (⨂[ℂ] j : Fin s, Sym[ℂ]^(lam j) (ℂ × ℂ)) :=
    fun f ↦ quaternionicResidualOrdinaryUntwistedTensorMap s m
      detectingPositive detectingNegative τ ⟨detectingTensor, hDetectingTensor⟩ lam
      (originalChamberFrobeniusMap a f)
  let chamberProductModel : TauCeti.Comodule.Hom ℂ globalCoordinates
      ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) (Fin τ.dim → ℂ) :=
    (show SectionFour.IsRationalProductCompactType detectingPositive detectingNegative τ from
      ⟨detectingTensor, hDetectingTensor⟩).choose
  have hTensorPositiveAction
      (X : LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ)
      (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :
      detectingTensorAction (X, 0) w =
        TensorProduct.map (quaternionicCompactMatrixAction (s + m) detectingPositive.action X)
          LinearMap.id w := by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v =>
      change quaternionicCompactMatrixAction (s + m) detectingPositive.action X u ⊗ₜ[ℂ] v +
        u ⊗ₜ[ℂ] quaternionicCompactMatrixAction s detectingNegative.action 0 v =
          quaternionicCompactMatrixAction (s + m) detectingPositive.action X u ⊗ₜ[ℂ] v
      rw [map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero]
  have hProductTensorTangent
      (Z : AlgebraicGroupLieAlgebra ℂ globalCoordinates)
      (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :
      TauCeti.Comodule.coactComponent (tangentFunctional globalCoordinates Z) w =
        detectingTensorAction (quaternionicCompactProductDefiningLieEquiv (s + m) s Z) w := by
    let L := productCoordinateInl (quaternionicCompactCoordinateAlgebra (s + m))
      (quaternionicCompactCoordinateAlgebra s)
    let R := productCoordinateInr (quaternionicCompactCoordinateAlgebra (s + m))
      (quaternionicCompactCoordinateAlgebra s)
    have hl : (quaternionicCompactDefiningLieEquiv (s + m)).symm
          (quaternionicCompactProductDefiningLieEquiv (s + m) s Z).1 =
        coordinateTangentMap (A := ℂ ⊗[ℝ] R[s + m]) (B := globalCoordinates) L Z := by
      change (quaternionicCompactDefiningLieEquiv (s + m)).symm
        (quaternionicCompactDefiningLieEquiv (s + m) (coordinateTangentMap (A := ℂ ⊗[ℝ] R[s + m]) (B := globalCoordinates) L Z)) = _
      exact (quaternionicCompactDefiningLieEquiv (s + m)).symm_apply_apply _
    have hr : (quaternionicCompactDefiningLieEquiv s).symm
          (quaternionicCompactProductDefiningLieEquiv (s + m) s Z).2 =
        coordinateTangentMap (A := ℂ ⊗[ℝ] R[s]) (B := globalCoordinates) R Z := by
      change (quaternionicCompactDefiningLieEquiv s).symm
        (quaternionicCompactDefiningLieEquiv s (coordinateTangentMap (A := ℂ ⊗[ℝ] R[s]) (B := globalCoordinates) R Z)) = _
      exact (quaternionicCompactDefiningLieEquiv s).symm_apply_apply _
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v =>
      have h₁ := congrArg (fun D ↦ lieAction (Fin detectingPositive.dim → ℂ) D u) hl.symm
      have h₂ := congrArg (fun D ↦ lieAction (Fin detectingNegative.dim → ℂ) D v) hr.symm
      exact (SectionFour.productRationalTensor_tangent (A₁ := R[s + m]) (A₂ := R[s])
        detectingPositive.action detectingNegative.action Z u v).trans
        (congrArg₂ (fun x y : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ) ↦ x + y)
          (congrArg (fun x : Fin detectingPositive.dim → ℂ ↦ x ⊗ₜ[ℂ] v) h₁)
          (congrArg (fun y : Fin detectingNegative.dim → ℂ ↦ u ⊗ₜ[ℂ] y) h₂))
  have hProductModelTangent
      (Z : AlgebraicGroupLieAlgebra ℂ globalCoordinates)
      (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :
      TauCeti.Comodule.coactComponent (tangentFunctional globalCoordinates Z)
          (chamberProductModel w) =
        chamberProductModel
          (detectingTensorAction (quaternionicCompactProductDefiningLieEquiv (s + m) s Z) w) :=
    (differential_natural Z chamberProductModel w).trans
      (congrArg chamberProductModel (hProductTensorTangent Z w))
  let untwistedTensorVector :
      ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) →ₗ[ℂ] (Fin τ.dim → ℂ) :=
    chamberProductModel.toLinearMap.comp (TensorProduct.map LinearMap.id
      (quaternionicCompactSymplecticRepresentation s detectingNegative.action
        (symplecticSignConjugatingElement (Fin s))))
  let chamberUntwistedTensorVector (a : QuaternionicOrdinaryChamber s) :
      ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) →ₗ[ℂ] (Fin τ.dim → ℂ) :=
    ((pointRepresentation τ.action) (chamberCompactReordering a)).comp untwistedTensorVector
  have hPointIntertwiner {B V W : Type} [CommRing B] [Bialgebra ℂ B] [AddCommGroup V] [Module ℂ V]
      [AddCommGroup W] [Module ℂ W] [c : TauCeti.Comodule ℂ B V]
      [d : TauCeti.Comodule ℂ B W]
      (p : B →ₐ[ℂ] ℂ) (f : TauCeti.Comodule.Hom ℂ B V W) (v : V) :
      atPoint p d (f v) = f (atPoint p c v) :=
    atPoint_natural (B := B) (c := c) (d := d) p f.toLinearMap f.map_coact v
  have hChamberUntwistedTensorProduct (a : QuaternionicOrdinaryChamber s)
      (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :
      chamberUntwistedTensorVector a w =
        chamberProductModel
          (TensorProduct.map
            (quaternionicCompactSymplecticRepresentation (s + m) detectingPositive.action
              (endQuaternionSymplecticHom (s + m) (chamberPositiveElement a)))
            ((quaternionicCompactSymplecticRepresentation s detectingNegative.action
              (endQuaternionSymplecticHom s (chamberNegativeElement a))).comp
              (quaternionicCompactSymplecticRepresentation s detectingNegative.action
                (symplecticSignConjugatingElement (Fin s)))) w) := by
    let P := endQuaternionSymplecticHom (s + m) (chamberPositiveElement a)
    let N := endQuaternionSymplecticHom s (chamberNegativeElement a)
    let U := quaternionicCompactSymplecticRepresentation (s + m) detectingPositive.action P
    let V := quaternionicCompactSymplecticRepresentation s detectingNegative.action N
    let Q := quaternionicCompactSymplecticRepresentation s detectingNegative.action
      (symplecticSignConjugatingElement (Fin s))
    let z := TensorProduct.map (LinearMap.id : Module.End ℂ (Fin detectingPositive.dim → ℂ)) Q w
    have hn := hPointIntertwiner (B := globalCoordinates) (chamberCompactReordering a).ofConv chamberProductModel z
    have ht := quaternionicTensor_at_symplectic_point (s + m) s
      detectingPositive.action detectingNegative.action P N z
    have hm := TensorProduct.map_map U V LinearMap.id Q w
    exact hn.trans (congrArg chamberProductModel.toLinearMap (ht.trans hm))
  let chamberPullbackCompact (a : QuaternionicOrdinaryChamber s) :=
    ((symplecticCoordinateLieEquiv (positiveChamberPermutation a)).symm.toLieHom).prodMap
      ((exchangeSignLieEquiv (Fin s)).toLieHom.comp
        (symplecticCoordinateLieEquiv a.1).symm.toLieHom)
  have hChamberTensorTangent (a : QuaternionicOrdinaryChamber s)
      (D : AlgebraicGroupLieAlgebra ℂ globalCoordinates)
      (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :
      TauCeti.Comodule.coactComponent (tangentFunctional globalCoordinates D)
          (chamberUntwistedTensorVector a w) =
        chamberUntwistedTensorVector a (detectingTensorAction
          (chamberPullbackCompact a (quaternionicCompactProductDefiningLieEquiv (s + m) s D)) w) := by
    let A := quaternionicCompactProductDefiningLieEquiv (s + m) s D
    let B := chamberPullbackCompact a A
    let G := quaternionicCompactSymplecticRepresentation (s + m) detectingPositive.action
      (endQuaternionSymplecticHom (s + m) (chamberPositiveElement a))
    let Q := quaternionicCompactSymplecticRepresentation s detectingNegative.action
      (symplecticSignConjugatingElement (Fin s))
    let N₀ := quaternionicCompactSymplecticRepresentation s detectingNegative.action
      (endQuaternionSymplecticHom s (chamberNegativeElement a))
    let N := N₀.comp Q
    let positiveAction := quaternionicCompactMatrixAction (s + m) detectingPositive.action
    let negativeAction := quaternionicCompactMatrixAction s detectingNegative.action
    have hpos (u : Fin detectingPositive.dim → ℂ) : positiveAction A.1 (G u) = G (positiveAction B.1 u) := by
      let Y := (symplecticCoordinateLieEquiv (positiveChamberPermutation a)).symm A.1
      have h := hNativePermutationCovariance detectingPositive.action (positiveChamberPermutation a) Y u
      dsimp only [Y] at h
      rw [LieEquiv.apply_symm_apply] at h
      exact h
    have hneg (v : Fin detectingNegative.dim → ℂ) : negativeAction A.2 (N v) = N (negativeAction B.2 v) := by
      let Y := (symplecticCoordinateLieEquiv a.1).symm A.2
      have h := hNativePermutationCovariance detectingNegative.action a.1 Y (Q v)
      dsimp only [Y] at h
      rw [LieEquiv.apply_symm_apply] at h
      change negativeAction A.2 (N v) = N₀ (negativeAction Y (Q v)) at h
      exact h.trans (congrArg N₀ (hQuarterTurnCompactCovariance detectingNegative.action Y v))
    have hTensor :
        (detectingTensorAction A).comp (TensorProduct.map G N) =
          (TensorProduct.map G N).comp (detectingTensorAction B) := by
      apply TensorProduct.ext'
      intro u v
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul]
      change (positiveAction A.1 (G u) ⊗ₜ[ℂ] N v) + (G u ⊗ₜ[ℂ] negativeAction A.2 (N v)) =
        TensorProduct.map G N ((positiveAction B.1 u ⊗ₜ[ℂ] v) + (u ⊗ₜ[ℂ] negativeAction B.2 v))
      rw [map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, hpos, hneg]
    calc
      _ = chamberProductModel (detectingTensorAction A (TensorProduct.map G N w)) := by
        rw [hChamberUntwistedTensorProduct, hProductModelTangent]
      _ = chamberProductModel (TensorProduct.map G N (detectingTensorAction B w)) :=
        congrArg chamberProductModel (LinearMap.congr_fun hTensor w)
      _ = _ := (hChamberUntwistedTensorProduct a _).symm
  let exchangeChamberCompact (a : QuaternionicOrdinaryChamber s) (e : Fin 2 ↪ Fin s) :=
    (chamberPullbackCompact a).comp
      ((quaternionicCompactProductDefiningLieEquiv (s + m) s).toLieHom.comp
        (exchangeAmbientCompactTangent s m e))
  let exchangeCoordinateExtension {I J K : Type} [Fintype I] [DecidableEq I]
      [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
      (e : I ⊕ J ≃ K) : Matrix (I ⊕ I) (I ⊕ I) ℂ →ₗ[ℂ] Matrix (K ⊕ K) (K ⊕ K) ℂ :=
    let B : Matrix (I ⊕ I) (I ⊕ I) ℂ →ₗ[ℂ] Matrix ((I ⊕ I) ⊕ (J ⊕ J))
        ((I ⊕ I) ⊕ (J ⊕ J)) ℂ :=
      { toFun := fun M ↦ Matrix.fromBlocks M 0 0 0
        map_add' := by intro M N; ext (i | i) (j | j) <;> simp [Matrix.fromBlocks]
        map_smul' := by intro c M; ext (i | i) (j | j) <;> simp [Matrix.fromBlocks] }
    (symplecticCoordinateReindex (S := ℂ) e).toLinearMap.comp
      ((quaternionicCompactBlockCoordinates I J).symm.toLinearMap.comp B)
  have hExchangeReindexSingle {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      (e : I ≃ J) (u v : I) (c : ℂ) :
      Matrix.reindexAlgEquiv ℂ ℂ e (Matrix.single u v c) = Matrix.single (e u) (e v) c :=
    Matrix.submatrix_single_equiv e.symm e.symm u v c
  have hExchangeExtensionSingle {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      [Fintype K] [DecidableEq K] (e : I ⊕ J ≃ K) (u v : I ⊕ I) (c : ℂ) :
      exchangeCoordinateExtension e (Matrix.single u v c) = Matrix.single (Sum.map (e ∘ Sum.inl) (e ∘ Sum.inl) u)
        (Sum.map (e ∘ Sum.inl) (e ∘ Sum.inl) v) c := by
    have hB : Matrix.fromBlocks (Matrix.single u v c)
        (0 : Matrix (I ⊕ I) (J ⊕ J) ℂ) (0 : Matrix (J ⊕ J) (I ⊕ I) ℂ) 0 =
        Matrix.single (.inl u) (.inl v) c := by
      ext (p | p) (q | q) <;> simp [Matrix.fromBlocks, Matrix.single_apply]
    change Matrix.reindexAlgEquiv ℂ ℂ (Equiv.sumCongr e e)
      (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.sumSumSumComm I J I J).symm
        (Matrix.fromBlocks (Matrix.single u v c) 0 0 0)) = _
    rw [hB, hExchangeReindexSingle, hExchangeReindexSingle]
    rcases u with u | u <;> rcases v with v | v <;> rfl
  have hExchangeMatrixUnits {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      (F G : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ)
      (h : ∀ i j c, F (Matrix.single i j c) = G (Matrix.single i j c)) (M : Matrix I I ℂ) :
      F M = G M := by
    calc
      F M = F (∑ i, ∑ j, Matrix.single i j (M i j)) :=
        congrArg F (Matrix.matrix_eq_sum_single M)
      _ = G (∑ i, ∑ j, Matrix.single i j (M i j)) := by
        simp only [map_sum]
        exact Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ h i j _))
      _ = G M := congrArg G (Matrix.matrix_eq_sum_single M).symm
  have hExchangePlaneLeviDifference (b : Fin 2 ↪ Fin s) :
      exchangePlaneLeviLieHom b (exchangeE 0, 0) = minusculeDifferenceRoot (b 1) (b 0) := by
    apply Subtype.ext
    change exchangeCoordinateExtension (exchangePlaneIndexEquiv b)
      (Matrix.single (.inl 1) (.inl 0) (1 : ℂ) - Matrix.single (.inr 0) (.inr 1) 1) = _
    rw [map_sub, hExchangeExtensionSingle, hExchangeExtensionSingle]
    ext (u | u) (v | v) <;> simp [exchangePlaneIndexEquiv_left, minusculeDifferenceRoot,
      SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix, Matrix.fromBlocks,
      Matrix.single_apply, Matrix.transpose_apply]
  have hExchangePlaneLeviLong (b : Fin 2 ↪ Fin s) :
      exchangePlaneLeviLieHom b (exchangeE 1, 0) = (1 / 2 : ℂ) • minusculeLongRoot (b 0) := by
    let X := TauCeti.slFinTwoBasis ℂ 0
    have hLine : minusculeLineLieHom (0 : Fin 2) X = (2 : ℂ) • exchangeE 1 := by
      dsimp only [X]
      rw [minusculeLineLieHom_basis]
      apply Subtype.ext
      change Matrix.fromBlocks 0
          (Matrix.single 0 0 (1 : ℂ) + Matrix.single 0 0 1) 0 0 =
        (2 : ℂ) • (Matrix.single (.inl 0) (.inr 0) 1 :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
      rw [two_smul]
      ext (u | u) (v | v) <;> simp [Matrix.single_apply, Sum.inr_ne_inl, Sum.inl_ne_inr]
    have hpair : (2 : ℂ) • (exchangeE 1,
        (0 : LieAlgebra.Symplectic.sp (ExchangePlaneComplement b) ℂ)) =
        (minusculeLineLieHom (0 : Fin 2) X, 0) :=
      Prod.ext hLine.symm (smul_zero _)
    have h : (2 : ℂ) • exchangePlaneLeviLieHom b (exchangeE 1, 0) = minusculeLongRoot (b 0) :=
      (map_smul (exchangePlaneLeviLieHom b) (2 : ℂ) (exchangeE 1, 0)).symm.trans
        ((congrArg (exchangePlaneLeviLieHom b) hpair).trans
          ((exchangePlaneLeviLieHom_line b 0 X).trans (minusculeLineLieHom_basis (b 0) 0)))
    rw [one_div, ← h, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  have hExchangeDifferencePositive (j k : Fin s) (hjk : j < k) :
      minusculeDifferenceRoot j k ∈ minusculePositiveAlgebra n := by
    obtain ⟨B, e, H, hcoord, hbase, _, hpos⟩ := exists_minusculePositiveAlgebra n
    have hAdj : StrictAnti (fun j : Fin s ↦ (minusculeCartanCoordinate j H).re) := by
      apply Fin.strictAnti_iff_succ_lt.mpr
      intro j
      let b := e.symm j.castSucc
      have h := (hbase b.val).mp (B.isPos_of_mem_support b.property)
      change 0 < ((IsKilling.rootSystem (minusculeCartan (I := Fin s))).root b H).re at h
      rw [hcoord b, show e b = j.castSucc from e.apply_symm_apply _] at h
      have hj : j.val + 1 < n + 1 := Nat.add_lt_add_right j.isLt 1
      simpa only [minusculeSimpleWeight, Fin.val_castSucc, hj, if_true, Fin.orderSucc_castSucc,
        LinearMap.sub_apply, Complex.sub_re, sub_pos] using h
    rw [hpos]
    apply LieSubmodule.mem_iSup_of_mem
      (minusculeCartanCoordinate j - minusculeCartanCoordinate k :
        Module.Dual ℂ (minusculeCartan (I := Fin s)))
    apply LieSubmodule.mem_iSup_of_mem (show
      0 < ((minusculeCartanCoordinate j - minusculeCartanCoordinate k) H).re from
        sub_pos.mpr (hAdj hjk))
    exact LieModule.weightSpace_le_genWeightSpace _ _ (minusculeDifferenceRoot_weight j k)
  have hLowestNegativeExchangeHighest (b : Fin 2 ↪ Fin s) (hOrder : b 1 < b 0) :
      ∃ v : Fin lowestNegativeType.dim → ℂ, v ≠ 0 ∧
        (∀ j : Fin s, quaternionicCompactMatrixAction s lowestNegativeType.action
          (minusculeDiagonal (Pi.single j (1 : ℂ))).val v = (lam j : ℂ) • v) ∧
        (∀ x y : ℂ, quaternionicCompactMatrixAction s lowestNegativeType.action
          (exchangePlaneLeviLieHom b (exchangeH x y, 0)) v =
            ((lam (b 1) : ℂ) * x + (lam (b 0) : ℂ) * y) • v) ∧
        quaternionicCompactMatrixAction s lowestNegativeType.action
          (exchangePlaneLeviLieHom b (exchangeE 0, 0)) v = 0 ∧
        quaternionicCompactMatrixAction s lowestNegativeType.action
          (exchangePlaneLeviLieHom b (exchangeE 1, 0)) v = 0 := by
    letI := lowestNegativeType.action
    let d := (lieAction (Fin lowestNegativeType.dim → ℂ)).comp
      (quaternionicCompactDefiningLieEquiv s).symm.toLieHom
    letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin s) ℂ)
        (Fin lowestNegativeType.dim → ℂ) := LieRingModule.compLieHom _ d
    letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin s) ℂ)
        (Fin lowestNegativeType.dim → ℂ) := LieModule.compLieHom _ d
    obtain ⟨v, hv⟩ := hLowestNegativeType
    have hWeight := (LieModule.mem_weightSpace _ _).mp hv.2.1
    have hCartan (a : Fin s → ℂ) : quaternionicCompactMatrixAction s lowestNegativeType.action
        (minusculeDiagonal a).val v = (∑ j, a j * (lam j : ℂ)) • v := by
      have h := hWeight (minusculeDiagonal a)
      change quaternionicCompactMatrixAction s lowestNegativeType.action (minusculeDiagonal a).val v =
        minusculeRowWeight (fun j ↦ (lam j : ℂ)) (minusculeDiagonal a) • v at h
      simpa only [minusculeRowWeight, LinearMap.sum_apply, LinearMap.smul_apply,
        minusculeCartanCoordinate_diagonal, smul_eq_mul, mul_comm] using h
    refine ⟨v, hv.1, ?_, ?_, ?_, ?_⟩
    · intro j
      simpa [Pi.single_apply] using hCartan (Pi.single j 1)
    · intro x y
      let a₀ : Fin 2 → ℂ := ![y, x]
      have hH : exchangeH x y = (minusculeDiagonal a₀).val := by
        apply Subtype.ext
        ext (u | u) (v | v) <;> fin_cases u <;> fin_cases v <;>
          simp [exchangeH, exchangeCartan, a₀, minusculeDiagonal, SectionFour.symplecticLevi,
            SectionFour.symplecticLeviMatrix, Matrix.fromBlocks, Matrix.diagonal_apply]
      have hz : (minusculeDiagonal (fun _ : ExchangePlaneComplement b ↦ (0 : ℂ))).val = 0 := by
        apply Subtype.ext
        simp [minusculeDiagonal, SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix]
      rw [hH, ← hz, exchangePlaneLeviLieHom_diagonal, hCartan]
      congr 1
      rw [← (exchangePlaneIndexEquiv b).sum_comp (fun j ↦
        Sum.elim a₀ (fun _ : ExchangePlaneComplement b ↦ (0 : ℂ))
          ((exchangePlaneIndexEquiv b).symm j) * (lam j : ℂ)), Fintype.sum_sum_type]
      simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, zero_mul,
        Finset.sum_const_zero, add_zero, Fin.sum_univ_two]
      simp only [exchangePlaneIndexEquiv_left, a₀, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · rw [hExchangePlaneLeviDifference]
      exact hv.2.2 _ (hExchangeDifferencePositive _ _ hOrder)
    · rw [hExchangePlaneLeviLong, map_smul, LinearMap.smul_apply]
      exact (congrArg (fun w : Fin lowestNegativeType.dim → ℂ ↦ (1 / 2 : ℂ) • w)
        (minuscule_highest_longRoot_annihilates n _ v hv (b 0))).trans (smul_zero _)
  have hExchangePlaneLeviReindex {r : ℕ} (π : Equiv.Perm (Fin r)) (e : Fin 2 ↪ Fin r)
      (Y : exchangeLie) :
      symplecticCoordinateLieEquiv π (exchangePlaneLeviLieHom (e.trans π.symm.toEmbedding) (Y, 0)) =
        exchangePlaneLeviLieHom e (Y, 0) := by
    let f := e.trans π.symm.toEmbedding
    apply Subtype.ext
    change (symplecticCoordinateReindex π) (exchangeCoordinateExtension (exchangePlaneIndexEquiv f) Y.val) =
      exchangeCoordinateExtension (exchangePlaneIndexEquiv e) Y.val
    apply hExchangeMatrixUnits ((symplecticCoordinateReindex π).toLinearMap.comp
      (exchangeCoordinateExtension (exchangePlaneIndexEquiv f))) (exchangeCoordinateExtension (exchangePlaneIndexEquiv e)) _ Y.val
    intro i j c
    change Matrix.reindexAlgEquiv ℂ ℂ (Equiv.sumCongr π π)
      (exchangeCoordinateExtension (exchangePlaneIndexEquiv f) (Matrix.single i j c)) =
        exchangeCoordinateExtension (exchangePlaneIndexEquiv e) (Matrix.single i j c)
    simp only [hExchangeExtensionSingle, hExchangeReindexSingle]
    rcases i with i | i <;> rcases j with j | j <;>
      simp [f, exchangePlaneIndexEquiv_left]
  have hExchangeChamberCompact_original (a : QuaternionicOrdinaryChamber s)
      (e : Fin 2 ↪ Fin s) (π : Equiv.Perm (Fin 2)) (X : exchangeLie) :
      let b := (π.toEmbedding.trans e).trans a.1.symm.toEmbedding
      exchangeChamberCompact a e (symplecticCoordinateLieEquiv π X) =
        (exchangePlaneLeviLieHom (b.trans (Fin.castAddEmb m)) (X, 0),
          exchangePlaneLeviLieHom b (X, 0)) := by
    intro b
    let f := π.toEmbedding.trans e
    let X₀ := symplecticCoordinateLieEquiv π X
    have hExtendPositive (e : Fin 2 ↪ Fin s) (Y : exchangeLie) :
        quaternionicCompactLinePositiveHom s m (exchangePlaneLeviLieHom e (Y, 0)) =
          exchangePlaneLeviLieHom (e.trans (Fin.castAddEmb m)) (Y, 0) := by
      let E₀ : Fin s ⊕ Fin m ≃ Fin (s + m) := finSumFinEquiv
      let f := e.trans (Fin.castAddEmb m)
      apply Subtype.ext
      change exchangeCoordinateExtension E₀ (exchangeCoordinateExtension (exchangePlaneIndexEquiv e) Y.val) = exchangeCoordinateExtension (exchangePlaneIndexEquiv f) Y.val
      apply hExchangeMatrixUnits ((exchangeCoordinateExtension E₀).comp (exchangeCoordinateExtension (exchangePlaneIndexEquiv e))) (exchangeCoordinateExtension (exchangePlaneIndexEquiv f)) _ Y.val
      intro i j c
      change exchangeCoordinateExtension E₀ (exchangeCoordinateExtension (exchangePlaneIndexEquiv e) (Matrix.single i j c)) =
        exchangeCoordinateExtension (exchangePlaneIndexEquiv f) (Matrix.single i j c)
      simp only [hExchangeExtensionSingle]
      rcases i with i | i <;> rcases j with j | j <;>
        simp [E₀, f, exchangePlaneIndexEquiv_left]
    have hRelabel : exchangePlaneLeviLieHom e (X₀, 0) = exchangePlaneLeviLieHom f (X, 0) := by
      apply Subtype.ext
      change exchangeCoordinateExtension (exchangePlaneIndexEquiv e) (symplecticCoordinateReindex π X.val) =
        exchangeCoordinateExtension (exchangePlaneIndexEquiv f) X.val
      apply hExchangeMatrixUnits ((exchangeCoordinateExtension (exchangePlaneIndexEquiv e)).comp (symplecticCoordinateReindex π).toLinearMap)
        (exchangeCoordinateExtension (exchangePlaneIndexEquiv f)) _ X.val
      intro i j c
      change exchangeCoordinateExtension (exchangePlaneIndexEquiv e)
        (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.sumCongr π π) (Matrix.single i j c)) =
        exchangeCoordinateExtension (exchangePlaneIndexEquiv f) (Matrix.single i j c)
      rw [hExchangeReindexSingle, hExchangeExtensionSingle, hExchangeExtensionSingle]
      rcases i with i | i <;> rcases j with j | j <;>
        simp [f, exchangePlaneIndexEquiv_left]
    have hSignComm (π : Equiv.Perm (Fin s)) (Y : LieAlgebra.Symplectic.sp (Fin s) ℂ) :
        symplecticCoordinateLieEquiv π (exchangeSignLieEquiv (Fin s) Y) =
          exchangeSignLieEquiv (Fin s) (symplecticCoordinateLieEquiv π Y) := by
      have hD : symplecticCoordinateReindex π (symplecticSignMatrix (Fin s) ℂ) =
          symplecticSignMatrix (Fin s) ℂ := by
        ext (i | i) (j | j) <;>
          simp [symplecticCoordinateReindex, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
            symplecticSignMatrix, Matrix.one_apply]
      apply Subtype.ext
      simp only [exchangeSignLieEquiv_val, symplecticCoordinateLieEquiv_val, map_mul, hD]
    have hSignTwice (Y : LieAlgebra.Symplectic.sp (Fin s) ℂ) :
        exchangeSignLieEquiv (Fin s) (exchangeSignLieEquiv (Fin s) Y) = Y := by
      let D := symplecticSignMatrix (Fin s) ℂ
      apply Subtype.ext
      simp only [exchangeSignLieEquiv_val]
      change D * (D * Y.val * D) * D = Y.val
      calc
        _ = (D * D) * Y.val * (D * D) := by noncomm_ring
        _ = _ := by simp only [D, symplecticSignMatrix_square, one_mul, mul_one]
    let Y := exchangePlaneLeviLieHom e (X₀, 0)
    have hPair : quaternionicCompactProductDefiningLieEquiv (s + m) s
        (exchangeAmbientCompactTangent s m e X₀) =
          (quaternionicCompactLinePositiveHom s m Y, exchangeSignLieEquiv (Fin s) Y) := by
      change quaternionicCompactProductDefiningLieEquiv (s + m) s
        ((quaternionicCompactProductDefiningLieEquiv (s + m) s).symm
          (quaternionicCompactLinePositiveHom s m Y, exchangeSignLieEquiv (Fin s) Y)) = _
      exact LieEquiv.apply_symm_apply _ _
    have hEmbeddings : (f.trans (Fin.castAddEmb m)).trans
        (positiveChamberPermutation a).symm.toEmbedding = b.trans (Fin.castAddEmb m) := by
      apply Function.Embedding.ext
      intro j
      apply (positiveChamberPermutation a).injective
      change positiveChamberPermutation a ((positiveChamberPermutation a).symm ((f j).castAdd m)) =
        positiveChamberPermutation a ((a.1.symm (f j)).castAdd m)
      rw [Equiv.apply_symm_apply, hPositiveChamberPermutationLine, Equiv.apply_symm_apply]
    change chamberPullbackCompact a (quaternionicCompactProductDefiningLieEquiv (s + m) s
      (exchangeAmbientCompactTangent s m e X₀)) = _
    rw [hPair]
    apply Prod.ext
    · change (symplecticCoordinateLieEquiv (positiveChamberPermutation a)).symm
          (quaternionicCompactLinePositiveHom s m (exchangePlaneLeviLieHom e (X₀, 0))) =
          exchangePlaneLeviLieHom (b.trans (Fin.castAddEmb m)) (X, 0)
      rw [hRelabel, hExtendPositive, ← hEmbeddings]
      exact ((symplecticCoordinateLieEquiv (positiveChamberPermutation a)).symm_apply_eq).2
        (hExchangePlaneLeviReindex (positiveChamberPermutation a) (f.trans (Fin.castAddEmb m)) X).symm
    · change exchangeSignLieEquiv (Fin s) ((symplecticCoordinateLieEquiv a.1).symm
          (exchangeSignLieEquiv (Fin s) Y)) = exchangePlaneLeviLieHom b (X, 0)
      apply (symplecticCoordinateLieEquiv a.1).injective
      change symplecticCoordinateLieEquiv a.1 (exchangeSignLieEquiv (Fin s)
        ((symplecticCoordinateLieEquiv a.1).symm (exchangeSignLieEquiv (Fin s) Y))) =
          symplecticCoordinateLieEquiv a.1 (exchangePlaneLeviLieHom b (X, 0))
      rw [hSignComm, LieEquiv.apply_symm_apply, hSignTwice]
      change exchangePlaneLeviLieHom e (X₀, 0) = _
      rw [hRelabel]
      exact (hExchangePlaneLeviReindex a.1 f X).symm
  have hExchangeChamberTensorAction (a : QuaternionicOrdinaryChamber s) (e : Fin 2 ↪ Fin s)
      (π : Equiv.Perm (Fin 2)) :
      letI := (chamberFamily t.val a).coaction
      let b := (π.toEmbedding.trans e).trans a.1.symm.toEmbedding
      ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V)
        (X : exchangeLie) (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)),
        (chamberFamily t.val a).action (exchangeAmbientLieHom s m e (symplecticCoordinateLieEquiv π X).val)
            (f (chamberUntwistedTensorVector a w)) =
          f (chamberUntwistedTensorVector a (detectingTensorAction
            ((exchangePlaneLeviLieHom (b.trans (Fin.castAddEmb m)) (X, 0),
          exchangePlaneLeviLieHom b (X, 0))) w)) := by
    letI := (chamberFamily t.val a).coaction
    intro b f X w
    let X₀ := symplecticCoordinateLieEquiv π X
    have h := (exchangeAmbientCompactMap_intertwines s m e (chamberFamily t.val a) f X₀
      (chamberUntwistedTensorVector a w)).trans (congrArg f
        (hChamberTensorTangent a (exchangeAmbientCompactTangent s m e X₀) w))
    change _ = f (chamberUntwistedTensorVector a
      (detectingTensorAction (exchangeChamberCompact a e (symplecticCoordinateLieEquiv π X)) w)) at h
    rw [hExchangeChamberCompact_original] at h
    exact h
  let chamberLowestVector (a : QuaternionicOrdinaryChamber s) :
      (Fin lowestNegativeType.dim → ℂ) →ₗ[ℂ] (Fin δ.dim → ℂ) :=
    ((pointRepresentation δ.action) (chamberCompactReordering a)).comp
      (lowestNegativeCoordinates.symm.toLinearMap.comp
        (lowestNegativeSymplectic lowestNegativeQuarterTurn))
  have hChamberLowestVectorCoordinates (a : QuaternionicOrdinaryChamber s)
      (v : Fin lowestNegativeType.dim → ℂ) :
      lowestNegativeCoordinates (chamberLowestVector a v) =
        lowestNegativeSymplectic (endQuaternionSymplecticHom s (chamberNegativeElement a))
          (lowestNegativeSymplectic lowestNegativeQuarterTurn v) := by
    have h := (hComplexMatrixPoint
      (endQuaternionSymplecticHom (s + m) (chamberPositiveElement a))
      (endQuaternionSymplecticHom s (chamberNegativeElement a))).symm
    change chamberCompactReordering a = _ at h
    change lowestNegativeCoordinates ((pointRepresentation δ.action) (chamberCompactReordering a)
      (lowestNegativeCoordinates.symm (lowestNegativeSymplectic lowestNegativeQuarterTurn v))) = _
    rw [h, hLowestNegativeSymplecticCoordinates, LinearEquiv.apply_symm_apply]
  have hExchangeChamberLowestAction (a : QuaternionicOrdinaryChamber s) (e : Fin 2 ↪ Fin s)
      (π : Equiv.Perm (Fin 2)) :
      letI := δ.action
      letI := (chamberFamily t.val a).coaction
      let b := (π.toEmbedding.trans e).trans a.1.symm.toEmbedding
      ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V)
        (X : exchangeLie) (v : Fin lowestNegativeType.dim → ℂ),
        (chamberFamily t.val a).action (exchangeAmbientLieHom s m e (symplecticCoordinateLieEquiv π X).val)
          (f (chamberLowestVector a v)) =
        f (chamberLowestVector a
          (quaternionicCompactMatrixAction s lowestNegativeType.action (exchangePlaneLeviLieHom b (X, 0)) v)) := by
    letI := δ.action
    letI := (chamberFamily t.val a).coaction
    intro b f X v
    let X₀ := symplecticCoordinateLieEquiv π X
    let D := exchangeAmbientCompactTangent s m e X₀
    let A := quaternionicCompactProductDefiningLieEquiv (s + m) s D
    let Y := (symplecticCoordinateLieEquiv a.1).symm A.2
    let d := quaternionicCompactMatrixAction s lowestNegativeType.action
    let Q := lowestNegativeSymplectic lowestNegativeQuarterTurn
    let G := lowestNegativeSymplectic (endQuaternionSymplecticHom s (chamberNegativeElement a))
    have hY : exchangeSignLieEquiv (Fin s) Y = exchangePlaneLeviLieHom b (X, 0) :=
      congrArg Prod.snd (hExchangeChamberCompact_original a e π X)
    have hG : d A.2 (G (Q v)) = G (d Y (Q v)) := by
      have h := hNativePermutationCovariance lowestNegativeType.action a.1 Y (Q v)
      dsimp only [Y] at h
      rw [LieEquiv.apply_symm_apply] at h
      exact h
    have hQ : d Y (Q v) = Q (d (exchangePlaneLeviLieHom b (X, 0)) v) := by
      have h := hQuarterTurnCompactCovariance lowestNegativeType.action Y v
      rw [hY] at h
      exact h
    have hd : TauCeti.Comodule.coactComponent (tangentFunctional globalCoordinates D)
        (chamberLowestVector a v) =
          chamberLowestVector a (d (exchangePlaneLeviLieHom b (X, 0)) v) := by
      apply lowestNegativeCoordinates.injective
      rw [hLowestNegativeDifferential, hChamberLowestVectorCoordinates, hChamberLowestVectorCoordinates]
      exact hG.trans (congrArg G hQ)
    exact (exchangeAmbientCompactMap_intertwines s m e (chamberFamily t.val a) f X₀
      (chamberLowestVector a v)).trans (congrArg f hd)
  have hChamberTensorOriginalEvaluation (a : QuaternionicOrdinaryChamber s) :
      letI := (chamberFamily t.val a).coaction
      ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V)
        (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)),
        chamberTensorFrobeniusMap a f w =
          quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a
            (f (chamberUntwistedTensorVector a w)) := by
    letI := (chamberFamily t.val a).coaction
    intro f w
    change quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam
        (originalChamberFrobeniusMap a f (untwistedTensorVector w)) =
      quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a
        (f ((pointRepresentation τ.action) (chamberCompactReordering a) (untwistedTensorVector w)))
    exact (hOriginalChamberFrobenius a f).choose_spec.1 (untwistedTensorVector w)
  have hChamberTensorFrobeniusNonzero (a : QuaternionicOrdinaryChamber s) :
      letI := (chamberFamily t.val a).coaction
      ∀ f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V,
        f ≠ 0 → chamberTensorFrobeniusMap a f ≠ 0 := by
    letI := (chamberFamily t.val a).coaction
    intro f hf hzero
    have hφ : originalChamberFrobeniusMap a f ≠ 0 :=
      (hOriginalChamberFrobenius a f).choose_spec.2 hf
    have hs := quaternionicResidualOrdinaryUntwistedTensorMap_surjective s m
      detectingPositive detectingNegative τ ⟨detectingTensor, hDetectingTensor⟩ lam
      (originalChamberFrobeniusMap a f) hφ
    obtain ⟨w, hw⟩ := hs (quaternionicResidualCoefficientHighest lam)
    change chamberTensorFrobeniusMap a f w = quaternionicResidualCoefficientHighest lam at hw
    rw [hzero] at hw
    exact quaternionicResidualCoefficientHighest_ne_zero lam hw.symm
  have hChamberTensorLine (a : QuaternionicOrdinaryChamber s) :
      letI := (chamberFamily t.val a).coaction
      ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V)
        (i : Fin s) (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
        (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)),
        chamberTensorFrobeniusMap a f
            (TensorProduct.map
                (quaternionicCompactMatrixAction (s + m) detectingPositive.action
                  (minusculeLineLieHom (i.castAdd m) X)) LinearMap.id w +
              TensorProduct.map LinearMap.id
                (quaternionicCompactMatrixAction s detectingNegative.action (minusculeLineLieHom i X)) w) =
          quaternionicSymmetricTensorFactorLieAction lam i X (chamberTensorFrobeniusMap a f w) := by
    letI := (chamberFamily t.val a).coaction
    intro f i X w
    exact quaternionicUntwistedTensorMap_line_differential s m
      detectingPositive detectingNegative τ ⟨detectingTensor, hDetectingTensor⟩ lam
      (originalChamberFrobeniusMap a f) i X w
  let exchangeFibreCartan (e : Fin 2 ↪ Fin s) :=
    ∑ j : ExchangePlaneComplement e,
      (quaternionicSymmetricTensorFactorLieAction lam j.val (TauCeti.slFinTwoBasis ℂ 2))
  have hExchangeFibreProjectionInjective (e : Fin 2 ↪ Fin s) :
      Set.InjOn (exchangeCoefficientPairProjection lam e)
        {v | exchangeFibreCartan e v =
          ((∑ j : ExchangePlaneComplement e, lam j.val : ℕ) : ℂ) • v} := by
    as_aux_lemma =>
      let C := ExchangePlaneComplement e
      let V (j : Fin s) := Sym[ℂ]^(lam j) (ℂ × ℂ)
      let W := ⨂[ℂ] j : Fin s, V j
      let W₂ := ⨂[ℂ] j : Fin 2, V (e j)
      let Wcompact := ⨂[ℂ] j : C, V j.val
      let «η» := PiTensorProduct.tprod ℂ (fun j : C ↦ quaternionicLineComplexHighest (lam j.val))
      let p := exchangeCoefficientPairProjection lam e
      let b := Module.Basis.finTwoProd ℂ
      let B (j : Fin s) (u : Fin (lam j) → Fin 2) : V j :=
        SymmetricPower.tprod ℂ (b ∘ u)
      let J := ∀ j : Fin s, Fin (lam j) → Fin 2
      let v (u : J) : W := PiTensorProduct.tprod ℂ (fun j ↦ B j (u j))
      let H := exchangeFibreCartan e
      let top : ℂ := (∑ j : C, lam j.val : ℕ)
      let n (u : Fin 2) : ℕ := if u = 0 then 0 else 1
      let ε (u : Fin 2) : ℂ := 1 - 2 * (n u : ℂ)
      let ν (u : J) : ℂ := ∑ j : C, ∑ k : Fin (lam j.val), ε (u j.val k)
      have hSpan : Submodule.span ℂ (Set.range v) = ⊤ := by
        apply top_unique
        rw [← PiTensorProduct.span_tprod_eq_top (R := ℂ) (s := V)]
        apply Submodule.span_le.mpr
        rintro _ ⟨x, rfl⟩
        have hx (j : Fin s) : x j ∈ Submodule.span ℂ (Set.range (B j)) := by
          rw [show Submodule.span ℂ (Set.range (B j)) = ⊤ from
            span_symmetricPower_basis_tensors b (lam j)]
          exact Submodule.mem_top
        choose c hc using fun j ↦ (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hx j)
        have hex : x = fun j ↦ ∑ u, c j u • B j u := funext (fun j ↦ (hc j).symm)
        rw [hex, (PiTensorProduct.tprod ℂ).map_sum]
        apply Submodule.sum_mem
        intro u _
        rw [(PiTensorProduct.tprod ℂ).map_smul_univ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self u))
      have hLine (j : Fin s) (u : Fin (lam j) → Fin 2) :
          quaternionicCompactLineSymmetricLieAction (lam j) (TauCeti.slFinTwoBasis ℂ 2) (B j u) =
            (∑ q, ε (u q)) • B j u := by
        let X := TauCeti.slFinTwoBasis ℂ 2
        let D := (LinearEquiv.finTwoArrow ℂ ℂ).conj
          (Matrix.toLinAlgEquiv' (quaternionicCompactLineDefiningMatrix X))
        have hD (q : Fin 2) : D (b q) = ε q • b q := by
          have hX : minusculeLineLieHom (0 : Fin 1) X =
              (minusculeDiagonal (Pi.single (0 : Fin 1) 1)).val :=
            minusculeLineLieHom_basis (0 : Fin 1) 2
          simp only [D, quaternionicCompactLineDefiningMatrix, hX]
          fin_cases q <;> norm_num [b, ε, n, LinearEquiv.conj_apply,
            Matrix.toLinAlgEquiv'_apply, Matrix.toLin'_apply, quaternionicCompactLineDefiningMatrix,
            minusculeLineLieHom_basis, minusculeDiagonal, SectionFour.symplecticLevi,
            SectionFour.symplecticLeviMatrix, Matrix.fromBlocks, Matrix.diagonal_apply,
            Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        change quaternionicCompactLineSymmetricLieAction (lam j) X
          (SymmetricPower.tprod ℂ (b ∘ u)) = _
        rw [quaternionicCompactLineSymmetricLieAction_derivation, symmetricPowerDerivation_tprod,
          Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro q _
        change SymmetricPower.tprod ℂ (Function.update (b ∘ u) q (D (b (u q)))) =
          ε (u q) • B j u
        rw [hD, (SymmetricPower.tprod ℂ).map_update_smul]
        exact congrArg (fun x ↦ ε (u q) • SymmetricPower.tprod ℂ x)
          (Function.update_eq_self q (b ∘ u))
      have hEigen (u : J) : H (v u) = ν u • v u := by
        change (∑ j : C, quaternionicSymmetricTensorFactorLieAction lam j.val
          (TauCeti.slFinTwoBasis ℂ 2)) (v u) = _
        rw [LinearMap.sum_apply, show ν u • v u = ∑ j : C, (∑ k, ε (u j.val k)) • v u from
          Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro j _
        change quaternionicSymmetricTensorFactorLieAction lam j.val (TauCeti.slFinTwoBasis ℂ 2)
          (PiTensorProduct.tprod ℂ (fun k ↦ B k (u k))) = _
        rw [quaternionicSymmetricTensorFactorLieAction_tprod, hLine,
          (PiTensorProduct.tprod ℂ).map_update_smul, Function.update_eq_self]
      have hTop (u : J) (hu : ν u = top) : ∀ j : C, ∀ k, u j.val k = 0 := by
        have hν : ν u = top - 2 * ((∑ j : C, ∑ k, n (u j.val k) : ℕ) : ℂ) := by
          simp only [ν, ε, top, Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum, nsmul_eq_mul, mul_one]
        have hz : ((∑ j : C, ∑ k, n (u j.val k) : ℕ) : ℂ) = 0 := by
          linear_combination (-1 / 2 : ℂ) * (hu - hν)
        have hs : (∑ j : C, ∑ k, n (u j.val k)) = 0 := Nat.cast_eq_zero.mp hz
        intro j k
        have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hs j (Finset.mem_univ j)
        have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hj k (Finset.mem_univ k)
        by_contra! hk'
        simp [n, hk'] at hk
      let σ : W ≃ₗ[ℂ] W₂ ⊗[ℂ] Wcompact :=
        (PiTensorProduct.reindex ℂ V (exchangePlaneIndexEquiv e).symm).trans
          (PiTensorProduct.tmulEquivDep ℂ (fun j ↦ V (exchangePlaneIndexEquiv e j))).symm
      let I := σ.symm.toLinearMap.comp ((TensorProduct.mk ℂ W₂ Wcompact).flip «η»)
      have hι (x : ∀ j, V j) :
          σ (PiTensorProduct.tprod ℂ x) =
            PiTensorProduct.tprod ℂ (fun j : Fin 2 ↦ x (e j)) ⊗ₜ[ℂ]
              PiTensorProduct.tprod ℂ (fun j : C ↦ x j.val) := by
        change (PiTensorProduct.tmulEquivDep ℂ (fun j ↦ V (exchangePlaneIndexEquiv e j))).symm
          (PiTensorProduct.reindex ℂ V (exchangePlaneIndexEquiv e).symm
            (PiTensorProduct.tprod ℂ x)) = _
        exact (congrArg (PiTensorProduct.tmulEquivDep ℂ
          (fun j ↦ V (exchangePlaneIndexEquiv e j))).symm
            (PiTensorProduct.reindex_tprod (R := ℂ) (s := V) (exchangePlaneIndexEquiv e).symm x)).trans
          (PiTensorProduct.tmulEquivDep_symm_apply ℂ (fun j ↦ V (exchangePlaneIndexEquiv e j))
            (fun j ↦ x (exchangePlaneIndexEquiv e j)))
      have hGen (u : J) (hu : ν u = top) : I (p (v u)) = v u := by
        have hh (j : C) : B j.val (u j.val) = quaternionicLineComplexHighest (lam j.val) := by
          change SymmetricPower.tprod ℂ (b ∘ u j.val) = _
          simp only [Function.comp_def, hTop u hu j, b, Module.Basis.finTwoProd_zero,
            quaternionicLineComplexHighest]
        change I (exchangeCoefficientPairProjection lam e
          (PiTensorProduct.tprod ℂ (fun j ↦ B j (u j)))) = _
        apply σ.injective
        rw [exchangeCoefficientPairProjection_tprod, hι]
        simp only [hh, quaternionicLineFirstCoefficient_highest, Finset.prod_const_one, one_smul]
        exact σ.apply_symm_apply _
      let W₀ := Submodule.span ℂ (Set.range fun u : {u : J // ν u = top} ↦ v u.val)
      let K := ⨆ z ∈ {z : ℂ | z ≠ top}, H.eigenspace z
      have hW₀ : W₀ ≤ H.eigenspace top := by
        apply Submodule.span_le.mpr
        rintro _ ⟨u, rfl⟩
        exact Module.End.mem_eigenspace_iff.mpr ((hEigen u.val).trans (congrArg (· • v u.val) u.property))
      have hId : W₀ ≤ (I.comp p - LinearMap.id).ker := by
        apply Submodule.span_le.mpr
        rintro _ ⟨u, rfl⟩
        exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hGen u.val u.property))
      have hAll : W₀ ⊔ K = ⊤ := by
        apply top_unique
        rw [← hSpan]
        apply Submodule.span_le.mpr
        rintro _ ⟨u, rfl⟩
        by_cases hu : ν u = top
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨u, hu⟩, rfl⟩)
        · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (ν u)
            (Submodule.mem_iSup_of_mem hu (Module.End.mem_eigenspace_iff.mpr (hEigen u))))
      have hDisjoint : Disjoint (H.eigenspace top) K := by
        exact H.eigenspaces_iSupIndep.disjoint_biSup
          (show top ∉ {z : ℂ | z ≠ top} from fun h ↦ h rfl)
      have hReconstruct (z : W) (hz : H z = top • z) : I (p z) = z := by
        have hm : z ∈ W₀ ⊔ K := by rw [hAll]; exact Submodule.mem_top
        obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hm
        have hY : y ∈ H.eigenspace top := by
          have hsub := (H.eigenspace top).sub_mem (Module.End.mem_eigenspace_iff.mpr hz) (hW₀ hx)
          rwa [← hxy, add_sub_cancel_left] at hsub
        have hy₀ : y = 0 := Submodule.disjoint_def.mp hDisjoint y hY hy
        rw [hy₀, add_zero] at hxy
        exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hId (hxy ▸ hx)))
      intro x hx y hy hxy
      exact (hReconstruct x hx).symm.trans ((congrArg I hxy).trans (hReconstruct y hy))
  have hOrdinaryPositiveResidualLine (j : Fin m)
      (g : Matrix.symplecticGroup (Fin 1) ℂ) :
      quaternionicOrdinaryCompactPositiveHom s m ℂ
          (1, symplecticLineInclusion (Fin m) ℂ j g) =
        symplecticLineInclusion (Fin (s + m)) ℂ (j.natAdd s) g := by
    have hcross (a : Fin s) (b : Fin m) : a.castAdd m ≠ b.natAdd s := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    have hcross' (a : Fin s) (b : Fin m) : b.natAdd s ≠ a.castAdd m := (hcross a b).symm
    apply Subtype.ext
    ext (u | u) (v | v)
    all_goals
      refine Fin.addCases (fun u ↦ ?_) (fun u ↦ ?_) u
    all_goals
      refine Fin.addCases (fun v ↦ ?_) (fun v ↦ ?_) v
    all_goals
      simp [quaternionicOrdinaryCompactPositiveHom, symplecticReindex,
        symplecticCoordinateReindex, symplecticDirectSum,
        quaternionicCompactBlockCoordinatesRing, symplecticLineInclusion,
        symplecticLineProduct, symplecticLineProductMatrix,
        Matrix.reindexAlgEquiv, Matrix.coe_reindexRingEquiv, Matrix.reindex_apply,
        symplecticLineIndices, Matrix.blockDiagonal_apply, Pi.mulSingle_apply,
        Matrix.fromBlocks, Matrix.one_apply, hcross, hcross']
  have hTrivialRationalPoint {B V : Type} [CommRing B] [HopfAlgebra ℂ B]
      [AddCommGroup V] [Module ℂ V] (p : B →ₐ[ℂ] ℂ) (v : V) :
      atPoint p (TauCeti.Comodule.trivial (R := ℂ) (C := B) (M := V)) v = v := by
    change LinearMap.tensorComponent p.toLinearMap (v ⊗ₜ[ℂ] (1 : B)) = v
    simp only [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_one, one_smul]
  have hTrivialRationalDifferential {B V : Type} [CommRing B] [HopfAlgebra ℂ B]
      [AddCommGroup V] [Module ℂ V] (D : AlgebraicGroupLieAlgebra ℂ B) (v : V) :
      letI : TauCeti.Comodule ℂ B V := TauCeti.Comodule.trivial
      lieAction V D v = 0 := by
    change LinearMap.tensorComponent (tangentFunctional B D) (v ⊗ₜ[ℂ] (1 : B)) = 0
    have hz : tangentFunctional B D 1 = 0 := by
      change Coalgebra.counit (R := ℂ) (D.val 1) = 0
      simp only [D.val.map_one_eq_zero, map_zero]
    rw [LinearMap.tensorComponent_tmul, hz, zero_smul]
  have hChamberTensorResidualLine (a : QuaternionicOrdinaryChamber s) :
      letI := (chamberFamily t.val a).coaction
      ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V)
        (j : Fin m) (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
        (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)),
        chamberTensorFrobeniusMap a f
          (TensorProduct.map (quaternionicCompactMatrixAction (s + m) detectingPositive.action
            (minusculeLineLieHom (j.natAdd s) X)) LinearMap.id w) = 0 := by
    letI := (chamberFamily t.val a).coaction
    intro f j X w
    let B := ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 1
    let U := (Fin detectingPositive.dim → ℂ)
    let V := (Fin detectingNegative.dim → ℂ)
    let W := (⨂[ℂ] k : Fin s, Sym[ℂ]^(lam k) (ℂ × ℂ))
    let l := quaternionicCompactLineRestriction (s + m) (j.natAdd s)
    let c₁ := corestrictRationalComodule l.toCoalgHom detectingPositive.action
    let c₂ : TauCeti.Comodule ℂ B V := TauCeti.Comodule.trivial
    letI := c₁
    letI := c₂
    let c : TauCeti.Comodule ℂ B (U ⊗[ℂ] V) := TauCeti.Comodule.tensor ℂ B U V
    let d : TauCeti.Comodule ℂ B W := TauCeti.Comodule.trivial
    let F := chamberTensorFrobeniusMap a f
    have hidentity (k : ℕ) : symmetricPowerLinearMap
        (symplecticLinePairAction (1 : Matrix.symplecticGroup (Fin 1) ℂ).val) k =
          LinearMap.id := by
      ext z
      calc
        _ = atPoint (quaternionicCompactComplexEval 1 1) (quaternionicCompactLineSymmetric k) z :=
          (LinearMap.congr_fun (quaternionicCompactLineSymmetric_atPoint k 1) z).symm
        _ = quaternionicCompactSymplecticRepresentation 1 (quaternionicCompactLineSymmetric k) 1 z :=
          (quaternionicCompactSymplecticRepresentation_apply 1 _ 1 z).symm
        _ = z := by rw [map_one, Module.End.one_apply]
    have hsource (g : Matrix.symplecticGroup (Fin 1) ℂ) (z : U ⊗[ℂ] V) :
        atPoint (quaternionicCompactComplexEval 1 g) c z =
          TensorProduct.map
            (quaternionicCompactSymplecticRepresentation (s + m) detectingPositive.action
              (symplecticLineInclusion (Fin (s + m)) ℂ (j.natAdd s) g)) LinearMap.id z := by
      have he : atPoint (quaternionicCompactComplexEval 1 g) c =
          TensorProduct.map
            (quaternionicCompactSymplecticRepresentation (s + m) detectingPositive.action
              (symplecticLineInclusion (Fin (s + m)) ℂ (j.natAdd s) g)) LinearMap.id := by
        apply TensorProduct.ext'
        intro u v
        rw [atPoint_tensor, hTrivialRationalPoint]
        have h := SectionFour.pairCoordinate_corestrict_atPoint l detectingPositive.action
          (quaternionicCompactComplexEval 1 g) u
        rw [quaternionicCompactLineRestriction_toAlgHom, quaternionicCompactLineCoordinate_point,
          quaternionicCompactSymplecticPointHom_eval] at h
        simpa only [TensorProduct.map_tmul, LinearMap.id_apply,
          quaternionicCompactSymplecticRepresentation_apply] using congrArg (fun z ↦ z ⊗ₜ[ℂ] v) h
      exact LinearMap.congr_fun he z
    have hcol : F.rTensor B ∘ₗ c.coact = d.coact ∘ₗ F := by
      apply colinear_of_algebraicPoints (quaternionicCompactAlgebraicPointsSeparate 1)
        (c := c) (d := d) F
      intro p z
      let g := quaternionicCompactSymplecticPointEquiv 1 (WithConv.toConv p)
      have hp : quaternionicCompactComplexEval 1 g = p := by
        have he := (quaternionicCompactSymplecticPointEquiv 1).symm_apply_apply (WithConv.toConv p)
        rw [quaternionicCompactSymplecticPointEquiv_symm] at he
        exact congrArg WithConv.ofConv he
      rw [← hp, hsource, hTrivialRationalPoint]
      have h := quaternionicResidualOrdinaryUntwistedTensorMap_product s m
        detectingPositive detectingNegative τ ⟨detectingTensor, hDetectingTensor⟩ lam
        (originalChamberFrobeniusMap a f)
        (1, symplecticLineInclusion (Fin m) ℂ j g) z
      change F (TensorProduct.map
        (quaternionicCompactSymplecticRepresentation (s + m) detectingPositive.action
          (quaternionicOrdinaryCompactPositiveHom s m ℂ
            (1, symplecticLineInclusion (Fin m) ℂ j g)))
        (quaternionicCompactSymplecticRepresentation s detectingNegative.action
          (symplecticLineProduct (Fin s) ℂ 1)) z) = _ at h
      simpa only [hOrdinaryPositiveResidualLine, map_one, Module.End.one_eq_id,
        Pi.one_apply, hidentity, PiTensorProduct.map_id, LinearMap.id_apply] using h
    let D := quaternionicCompactLineTangentHom X
    letI := c
    letI := d
    let Φ : TauCeti.Comodule.Hom ℂ B (U ⊗[ℂ] V) W := ⟨F, hcol⟩
    have hpositive (u : U) :
        (letI := c₁; lieAction U D u) =
          quaternionicCompactMatrixAction (s + m) detectingPositive.action
            (minusculeLineLieHom (j.natAdd s) X) u := by
      have ht : coordinateTangentMap l D =
          (quaternionicCompactDefiningLieEquiv (s + m)).symm
            (minusculeLineLieHom (j.natAdd s) X) := by
        apply (quaternionicCompactDefiningLieEquiv (s + m)).injective
        exact (quaternionicCompactLineRestriction_tangent (s + m) (j.natAdd s) X).trans
          ((quaternionicCompactDefiningLieEquiv (s + m)).apply_symm_apply _).symm
      change LinearMap.tensorComponent (tangentFunctional B D)
        (TensorProduct.map LinearMap.id l.toCoalgHom.toLinearMap
          (detectingPositive.action.coact u)) = _
      rw [LinearMap.tensorComponent_map]
      change LinearMap.tensorComponent
        ((tangentFunctional B D).comp l.toCoalgHom.toLinearMap)
          (detectingPositive.action.coact u) = _
      rw [← coordinateTangentMap_functional, ht]
      rfl
    have htensor (z : U ⊗[ℂ] V) :
        lieAction (U ⊗[ℂ] V) D z = TensorProduct.map
          (quaternionicCompactMatrixAction (s + m) detectingPositive.action
            (minusculeLineLieHom (j.natAdd s) X)) LinearMap.id z := by
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul u v =>
        have h : lieAction (U ⊗[ℂ] V) D (u ⊗ₜ[ℂ] v) =
            lieAction U D u ⊗ₜ[ℂ] v + u ⊗ₜ[ℂ] lieAction V D v :=
          differential_tensor (B := B) D u v
        rw [hpositive, hTrivialRationalDifferential, TensorProduct.tmul_zero, add_zero] at h
        exact h
    have hn := differential_natural D Φ w
    change lieAction W D (F w) = F (lieAction (U ⊗[ℂ] V) D w) at hn
    rw [hTrivialRationalDifferential] at hn
    exact (congrArg F (htensor w)).symm.trans hn.symm
  let endCoefficientProjection (a : QuaternionicOrdinaryChamber s) :
      (⨂[ℂ] j : Fin s, Sym[ℂ]^(lam j) (ℂ × ℂ)) →ₗ[ℂ]
        Sym[ℂ]^(quaternionicChamberDegrees a lam 0) (ℂ × ℂ) :=
    (TensorProduct.rid ℂ (Sym[ℂ]^(quaternionicChamberDegrees a lam 0) (ℂ × ℂ))).toLinearMap.comp
      ((TensorProduct.map LinearMap.id
        (quaternionicResidualFirstCoefficient
          (fun j : Fin n ↦ quaternionicChamberDegrees a lam j.succ))).comp
        ((piTensorHeadTail
          (fun j : Fin s ↦ Sym[ℂ]^(quaternionicChamberDegrees a lam j) (ℂ × ℂ))).toLinearMap.comp
            (PiTensorProduct.reindex ℂ
              (fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)) a.1).toLinearMap))
  have hEndCoefficientProjectionTensor (a : QuaternionicOrdinaryChamber s)
      (v : ∀ j : Fin s, Sym[ℂ]^(lam j) (ℂ × ℂ)) :
      endCoefficientProjection a (PiTensorProduct.tprod ℂ v) =
        (∏ j : Fin n, quaternionicLineFirstCoefficient
          (lam (a.1.symm j.succ)) (v (a.1.symm j.succ))) • v (a.1.symm 0) := by
    dsimp only [endCoefficientProjection, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [PiTensorProduct.reindex_tprod, piTensorHeadTail_tprod, TensorProduct.map_tmul,
      LinearMap.id_apply, TensorProduct.rid_tmul]
    simp only [quaternionicResidualFirstCoefficient, PiTensorProduct.lift.tprod,
      MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
  have hExchangeComplementCartanSum (e : Fin 2 ↪ Fin s) :
      (exchangePlaneComplementTotal (e.trans (Fin.castAddEmb m)), exchangePlaneComplementTotal e) =
        (∑ j : ExchangePlaneComplement e,
          ((minusculeDiagonal (Pi.single (j.val.castAdd m) (1 : ℂ))).val,
            (minusculeDiagonal (Pi.single j.val (1 : ℂ))).val)) +
        ∑ j : Fin m, ((minusculeDiagonal (Pi.single (j.natAdd s) (1 : ℂ))).val, 0) := by
    let diagonal (r : ℕ) : (Fin r → ℂ) →ₗ[ℂ] LieAlgebra.Symplectic.sp (Fin r) ℂ :=
      (SectionFour.symplecticLevi (I := Fin r)).toLinearMap.comp (Matrix.diagonalLinearMap (Fin r) ℂ ℂ)
    have hComp {r : ℕ} (g : Fin 2 ↪ Fin r) :
        exchangePlaneComplementTotal g = diagonal r (fun j ↦ if j ∈ Set.range g then 0 else 1) := by
      have hz : (minusculeDiagonal (fun _ : Fin 2 ↦ (0 : ℂ))).val = 0 := by
        apply Subtype.ext
        simp [minusculeDiagonal, SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix]
      change exchangePlaneLeviLieHom g
        (0, (minusculeDiagonal (fun _ : ExchangePlaneComplement g ↦ (1 : ℂ))).val) = _
      rw [← hz, exchangePlaneLeviLieHom_diagonal]
      change (minusculeDiagonal _).val = (minusculeDiagonal _).val
      congr 1
      apply congrArg minusculeDiagonal
      funext j
      obtain ⟨j, rfl⟩ := (exchangePlaneIndexEquiv g).surjective j
      rw [Equiv.symm_apply_apply]
      rcases j with (j | j)
      · simp [exchangePlaneIndexEquiv_left]
      · simp [exchangePlaneIndexEquiv_right, j.property]
    let χ : Fin s → ℂ := fun j ↦ if j ∈ Set.range e then 0 else 1
    let positiveCharacter : Fin (s + m) → ℂ :=
      fun j ↦ Sum.elim χ (fun _ : Fin m ↦ 1) (finSumFinEquiv.symm j)
    let p :
      (Fin (s + m) → ℂ) →ₗ[ℂ] (Fin s → ℂ) := LinearMap.pi fun j : Fin s ↦ LinearMap.proj (j.castAdd m)
    let D := (diagonal (s + m)).prod ((diagonal s).comp p)
    have hD : D positiveCharacter =
        (exchangePlaneComplementTotal (e.trans (Fin.castAddEmb m)), exchangePlaneComplementTotal e) := by
      rw [hComp, hComp]
      apply Prod.ext
      · change diagonal (s + m) positiveCharacter = diagonal (s + m) _
        congr 1
        funext j
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
        · have h : j.castAdd m ∈ Set.range (e.trans (Fin.castAddEmb m)) ↔ j ∈ Set.range e := by
            simp only [Set.mem_range, Function.Embedding.trans_apply, Fin.castAddEmb_apply,
              Fin.castAdd_inj]
          simp only [positiveCharacter, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, χ, h]
        · have h : j.natAdd s ∉ Set.range (e.trans (Fin.castAddEmb m)) := by
            rintro ⟨k, hk⟩
            have hh := congrArg Fin.val hk
            simp only [Function.Embedding.trans_apply, Fin.castAddEmb_apply,
              Fin.val_castAdd, Fin.val_natAdd] at hh
            omega
          simp only [positiveCharacter, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr, if_neg h]
      · change diagonal s (p positiveCharacter) = diagonal s χ
        congr 1
        funext j
        simp [p, positiveCharacter]
    have hPaired (j : Fin s) :
        D (Pi.single (j.castAdd m) (1 : ℂ)) =
          ((minusculeDiagonal (Pi.single (j.castAdd m) (1 : ℂ))).val,
            (minusculeDiagonal (Pi.single j (1 : ℂ))).val) := by
      have hp : p (Pi.single (j.castAdd m) (1 : ℂ)) = Pi.single j 1 := by
        ext k
        simp [p, Pi.single_apply]
      change (diagonal (s + m) _, diagonal s (p _)) = _
      rw [hp]
      rfl
    have hResidual (j : Fin m) :
        D (Pi.single (j.natAdd s) (1 : ℂ)) =
          ((minusculeDiagonal (Pi.single (j.natAdd s) (1 : ℂ))).val, 0) := by
      have hp : p (Pi.single (j.natAdd s) (1 : ℂ)) = 0 := by
        ext k
        have h : k.castAdd m ≠ j.natAdd s := by
          intro h
          have hh := congrArg Fin.val h
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hh
          omega
        simp [p, Pi.single_apply, h, Ne.symm h]
      change (diagonal (s + m) _, diagonal s (p _)) = _
      rw [hp, map_zero]
      rfl
    have hrow : (∑ j : Fin (s + m), positiveCharacter j • Pi.single j (1 : ℂ)) = positiveCharacter := by
      ext j
      simp [Pi.single_apply]
    rw [← hD, ← hrow, map_sum, Fin.sum_univ_add]
    simp only [map_smul, hPaired, hResidual, positiveCharacter, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr, one_smul]
    congr 1
    rw [← (exchangePlaneIndexEquiv e).sum_comp (fun j ↦ χ j •
      ((minusculeDiagonal (Pi.single (j.castAdd m) (1 : ℂ))).val,
        (minusculeDiagonal (Pi.single j (1 : ℂ))).val)), Fintype.sum_sum_type]
    have hfront (j : Fin 2) : χ (e j) = 0 := if_pos ⟨j, rfl⟩
    have hback (j : ExchangePlaneComplement e) : χ j.val = 1 := if_neg j.property
    simp only [exchangePlaneIndexEquiv_left, exchangePlaneIndexEquiv_right,
      hfront, hback, zero_smul, one_smul, Finset.sum_const_zero, zero_add]
  have hExchangeFrobeniusCartan (a : QuaternionicOrdinaryChamber s) :
      letI := (chamberFamily t.val a).coaction
      ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V)
        (e : Fin 2 ↪ Fin s) (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)),
        chamberTensorFrobeniusMap a f
          (detectingTensorAction (exchangePlaneComplementTotal (e.trans (Fin.castAddEmb m)),
            exchangePlaneComplementTotal e) w) =
          exchangeFibreCartan e (chamberTensorFrobeniusMap a f w) := by
    letI := (chamberFamily t.val a).coaction
    intro f e w
    let X := TauCeti.slFinTwoBasis ℂ 2
    have hline (j : ExchangePlaneComplement e) :
        chamberTensorFrobeniusMap a f
          (detectingTensorAction ((minusculeDiagonal (Pi.single (j.val.castAdd m) (1 : ℂ))).val,
            (minusculeDiagonal (Pi.single j.val (1 : ℂ))).val) w) =
            quaternionicSymmetricTensorFactorLieAction lam j.val X (chamberTensorFrobeniusMap a f w) := by
      have h := hChamberTensorLine a f j.val X w
      dsimp only [X] at h
      rw [minusculeLineLieHom_basis, minusculeLineLieHom_basis] at h
      exact h
    have hresidual (j : Fin m) :
        chamberTensorFrobeniusMap a f
          (detectingTensorAction ((minusculeDiagonal (Pi.single (j.natAdd s) (1 : ℂ))).val, 0) w) = 0 := by
      rw [hTensorPositiveAction]
      have h := hChamberTensorResidualLine a f j X w
      dsimp only [X] at h
      rw [minusculeLineLieHom_basis] at h
      exact h
    rw [hExchangeComplementCartanSum]
    simp only [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply,
      exchangeFibreCartan, hline, hresidual, Finset.sum_const_zero, add_zero]
    rfl
  have hEndCoefficientProjectionHighest (a : QuaternionicOrdinaryChamber s) :
      endCoefficientProjection a (quaternionicResidualCoefficientHighest lam) =
        quaternionicLineComplexHighest (quaternionicChamberDegrees a lam 0) := by
    rw [quaternionicResidualCoefficientHighest, hEndCoefficientProjectionTensor]
    simp only [quaternionicLineFirstCoefficient_highest, Finset.prod_const_one, one_smul]
  have hEndCoefficientProjectionFactor (a : QuaternionicOrdinaryChamber s)
      (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
      (z : ⨂[ℂ] j : Fin s, Sym[ℂ]^(lam j) (ℂ × ℂ)) :
      endCoefficientProjection a
          (quaternionicSymmetricTensorFactorLieAction lam (a.1.symm 0) X z) =
        quaternionicCompactLineSymmetricLieAction (quaternionicChamberDegrees a lam 0) X
          (endCoefficientProjection a z) := by
    have he : (endCoefficientProjection a).comp
        (quaternionicSymmetricTensorFactorLieAction lam (a.1.symm 0) X) =
        (quaternionicCompactLineSymmetricLieAction (quaternionicChamberDegrees a lam 0) X).comp
          (endCoefficientProjection a) := by
      apply LinearMap.ext_on_range (PiTensorProduct.span_tprod_eq_top (R := ℂ)
        (s := fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)))
      intro v
      let u := quaternionicCompactLineSymmetricLieAction (lam (a.1.symm 0)) X (v (a.1.symm 0))
      have htail : (∏ j : Fin n, quaternionicLineFirstCoefficient (lam (a.1.symm j.succ))
          (Function.update v (a.1.symm 0) u (a.1.symm j.succ))) =
          ∏ j : Fin n, quaternionicLineFirstCoefficient (lam (a.1.symm j.succ))
            (v (a.1.symm j.succ)) := by
        apply Finset.prod_congr rfl
        intro j _
        rw [Function.update_of_ne (a.1.symm.injective.ne (Fin.succ_ne_zero j))]
      simp only [LinearMap.comp_apply]
      rw [quaternionicSymmetricTensorFactorLieAction_tprod,
        hEndCoefficientProjectionTensor, htail, Function.update_self,
        hEndCoefficientProjectionTensor, map_smul]
    exact LinearMap.congr_fun he z
  let endTensorFrobeniusMap (a : QuaternionicOrdinaryChamber s) :
      letI := (chamberFamily t.val a).coaction
      TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V →
        ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) →ₗ[ℂ]
          Sym[ℂ]^(quaternionicChamberDegrees a lam 0) (ℂ × ℂ) :=
    fun f ↦ (endCoefficientProjection a).comp (chamberTensorFrobeniusMap a f)
  have hEndTensorFrobeniusLine (a : QuaternionicOrdinaryChamber s) :
      letI := (chamberFamily t.val a).coaction
      ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V)
        (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
        (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)),
        endTensorFrobeniusMap a f
            (TensorProduct.map
                (quaternionicCompactMatrixAction (s + m) detectingPositive.action
                  (minusculeLineLieHom ((a.1.symm 0).castAdd m) X)) LinearMap.id w +
              TensorProduct.map LinearMap.id
                (quaternionicCompactMatrixAction s detectingNegative.action
                  (minusculeLineLieHom (a.1.symm 0) X)) w) =
          quaternionicCompactLineSymmetricLieAction (quaternionicChamberDegrees a lam 0) X
            (endTensorFrobeniusMap a f w) := by
    letI := (chamberFamily t.val a).coaction
    intro f X w
    exact (congrArg (endCoefficientProjection a)
      (hChamberTensorLine a f (a.1.symm 0) X w)).trans
        (hEndCoefficientProjectionFactor a X (chamberTensorFrobeniusMap a f w))
  let endTensorPositiveBlocks (a : QuaternionicOrdinaryChamber s) :=
    (symplecticCoordinateLieEquiv ((quaternionicFirstEndPositiveIndices n m).trans
      (positiveChamberPermutation a).symm)).toLieHom.comp
        (quaternionicCompactBlockLieHom (Fin (1 + m)) (Fin n))
  let endTensorNegativeBlocks (a : QuaternionicOrdinaryChamber s) :=
    (symplecticCoordinateLieEquiv ((quaternionicFirstEndNegativeIndices n).trans
      a.1.symm)).toLieHom.comp (quaternionicCompactBlockLieHom (Fin 1) (Fin n))
  let endTensorLocalHom (a : QuaternionicOrdinaryChamber s) :=
    ((endTensorPositiveBlocks a).comp
      (LieHom.inl ℂ (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
        (LieAlgebra.Symplectic.sp (Fin n) ℂ))).prodMap
      ((endTensorNegativeBlocks a).comp
        (LieHom.inl ℂ (LieAlgebra.Symplectic.sp (Fin 1) ℂ)
          (LieAlgebra.Symplectic.sp (Fin n) ℂ)))
  let endTensorComplementHom (a : QuaternionicOrdinaryChamber s) :=
    ((endTensorPositiveBlocks a).comp
      (LieHom.inr ℂ (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
        (LieAlgebra.Symplectic.sp (Fin n) ℂ))).prodMap
      ((endTensorNegativeBlocks a).comp
        (LieHom.inr ℂ (LieAlgebra.Symplectic.sp (Fin 1) ℂ)
          (LieAlgebra.Symplectic.sp (Fin n) ℂ)))
  let endTensorLocalLie (a : QuaternionicOrdinaryChamber s) := (endTensorLocalHom a).range
  have hEndTensorPositivePermutation (a : QuaternionicOrdinaryChamber s)
      (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ) :
      symplecticCoordinateLieEquiv (positiveChamberPermutation a)
          (endTensorPositiveBlocks a (X, 0)) =
        quaternionicFirstEndPositiveCompactHom n m X := by
    apply Subtype.ext
    change symplecticCoordinateReindex (positiveChamberPermutation a)
        (symplecticCoordinateReindex
          ((quaternionicFirstEndPositiveIndices n m).trans (positiveChamberPermutation a).symm)
          (quaternionicCompactBlockLieHom (Fin (1 + m)) (Fin n) (X, 0)).val) =
      symplecticCoordinateReindex (quaternionicFirstEndPositiveIndices n m)
        (quaternionicCompactBlockLieHom (Fin (1 + m)) (Fin n) (X, 0)).val
    ext (u | u) (v | v) <;>
      simp [symplecticCoordinateReindex, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]
  have hEndTensorLocalPositivePair (a : QuaternionicOrdinaryChamber s)
      (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ) :
      endTensorLocalHom a (X, 0) = (endTensorPositiveBlocks a (X, 0), 0) := by
    change (endTensorPositiveBlocks a (X, 0), endTensorNegativeBlocks a (0, 0)) = _
    have hz : endTensorNegativeBlocks a (0, 0) = 0 :=
      (endTensorNegativeBlocks a).map_zero
    rw [hz]
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
  have hFirstEndCompactPair (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
      (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) :
      quaternionicCompactProductDefiningLieEquiv (n + 1 + m) (n + 1)
          (quaternionicFirstEndCompactTangent n m
            ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm (X, Y))) =
        (quaternionicFirstEndPositiveCompactHom n m X, quaternionicFirstEndNegativeCompactHom n Y) := by
    let E := quaternionicCompactProductDefiningLieEquiv (n + 1 + m) (n + 1)
    let D := quaternionicCompactProductDefiningLieEquiv (1 + m) 1
    let L := (quaternionicFirstEndPositiveCompactHom n m).prodMap
      (quaternionicFirstEndNegativeCompactHom n)
    change E (E.symm (L (D (D.symm (X, Y))))) = L (X, Y)
    exact (E.apply_symm_apply (L (D (D.symm (X, Y))))).trans
      (congrArg L (D.apply_symm_apply (X, Y)))
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
  have hEndChamberVectorPositiveAction (a : QuaternionicOrdinaryChamber s)
      (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
      (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :
      TauCeti.Comodule.coactComponent
          (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1)) (quaternionicFirstEndCompactTangent n m
            ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm (X, 0))))
          (chamberUntwistedTensorVector a w) =
        chamberUntwistedTensorVector a
          (detectingTensorAction (endTensorLocalHom a (X, 0)) w) := by
    let Z := quaternionicFirstEndCompactTangent n m
      ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm (X, 0))
    have hZ : quaternionicCompactProductDefiningLieEquiv (n + 1 + m) (n + 1) Z =
        (quaternionicFirstEndPositiveCompactHom n m X, 0) := by
      exact (hFirstEndCompactPair X 0).trans (Prod.ext rfl (quaternionicFirstEndNegativeCompactHom n).map_zero)
    let P := symplecticCoordinateLieEquiv (positiveChamberPermutation a)
    let Q := symplecticCoordinateLieEquiv a.1
    have hp : P.symm (quaternionicFirstEndPositiveCompactHom n m X) =
        endTensorPositiveBlocks a (X, 0) :=
      (congrArg P.symm (hEndTensorPositivePermutation a X).symm).trans (P.symm_apply_apply _)
    have hn : exchangeSignLieEquiv (Fin s) (Q.symm 0) = 0 :=
      (congrArg (exchangeSignLieEquiv (Fin s)) Q.symm.map_zero).trans (map_zero _)
    have hpair : chamberPullbackCompact a (quaternionicCompactProductDefiningLieEquiv (n + 1 + m) (n + 1) Z) =
        endTensorLocalHom a (X, 0) :=
      by
        refine (congrArg (chamberPullbackCompact a) hZ).trans ?_
        rw [hEndTensorLocalPositivePair]
        exact Prod.ext hp hn
    have ht := hChamberTensorTangent a
    dsimp only [globalCoordinates, s] at ht
    have hw := ht Z w
    exact hw.trans (congrArg (fun B ↦ chamberUntwistedTensorVector a (detectingTensorAction B w)) hpair)
  have hEndTensorNegativePermutation (a : QuaternionicOrdinaryChamber s)
      (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) :
      symplecticCoordinateLieEquiv a.1 (endTensorNegativeBlocks a (Y, 0)) =
        quaternionicFirstEndNegativeCompactHom n Y := by
    have cancel {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
        (e : I ≃ J) (p : J ≃ J) (X : LieAlgebra.Symplectic.sp I ℂ) :
        symplecticCoordinateLieEquiv p (symplecticCoordinateLieEquiv (e.trans p.symm) X) =
          symplecticCoordinateLieEquiv e X := by
      apply Subtype.ext
      simp only [symplecticCoordinateLieEquiv_val]
      ext (u | u) (v | v) <;>
        simp [symplecticCoordinateReindex, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]
    exact cancel (quaternionicFirstEndNegativeIndices n) a.1
      (quaternionicCompactBlockLieHom (Fin 1) (Fin n) (Y, 0))
  have hEndTensorNegativeSign (a : QuaternionicOrdinaryChamber s)
      (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) :
      exchangeSignLieEquiv (Fin s) (endTensorNegativeBlocks a (Y, 0)) =
        endTensorNegativeBlocks a (exchangeSignLieEquiv (Fin 1) Y, 0) := by
    let e := (quaternionicFirstEndNegativeIndices n).trans a.1.symm
    let C := quaternionicCompactBlockCoordinates (Fin 1) (Fin n)
    have hD : symplecticCoordinateReindex e (symplecticSignMatrix (Fin 1 ⊕ Fin n) ℂ) =
        symplecticSignMatrix (Fin s) ℂ := by
      ext (u | u) (v | v) <;>
        simp [symplecticCoordinateReindex, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
          symplecticSignMatrix, Matrix.one_apply]
    have hC : C (symplecticSignMatrix (Fin 1 ⊕ Fin n) ℂ) =
        Matrix.fromBlocks (symplecticSignMatrix (Fin 1) ℂ) 0 0 (symplecticSignMatrix (Fin n) ℂ) := by
      ext ((u | u) | (u | u)) ((v | v) | (v | v)) <;>
        simp [C, quaternionicCompactBlockCoordinates, Matrix.reindexAlgEquiv, Matrix.reindex_apply,
          symplecticSignMatrix, Matrix.one_apply]
    have hb : (exchangeSignLieEquiv (Fin 1 ⊕ Fin n)
          (quaternionicCompactBlockLieHom (Fin 1) (Fin n) (Y, 0))).val =
        (quaternionicCompactBlockLieHom (Fin 1) (Fin n) (exchangeSignLieEquiv (Fin 1) Y, 0)).val := by
      apply C.injective
      rw [exchangeSignLieEquiv_val, map_mul, map_mul, hC]
      change Matrix.fromBlocks (symplecticSignMatrix (Fin 1) ℂ) 0 0 (symplecticSignMatrix (Fin n) ℂ) *
          C (C.symm (Matrix.fromBlocks Y.val 0 0 0)) *
          Matrix.fromBlocks (symplecticSignMatrix (Fin 1) ℂ) 0 0 (symplecticSignMatrix (Fin n) ℂ) =
        C (C.symm (Matrix.fromBlocks (exchangeSignLieEquiv (Fin 1) Y).val 0 0 0))
      simp [AlgEquiv.apply_symm_apply, exchangeSignLieEquiv_val, Matrix.fromBlocks_multiply]
    apply Subtype.ext
    change (exchangeSignLieEquiv (Fin s) (symplecticCoordinateLieEquiv e
        (quaternionicCompactBlockLieHom (Fin 1) (Fin n) (Y, 0)))).val =
      (symplecticCoordinateLieEquiv e
        (quaternionicCompactBlockLieHom (Fin 1) (Fin n) (exchangeSignLieEquiv (Fin 1) Y, 0))).val
    simpa only [exchangeSignLieEquiv_val, symplecticCoordinateLieEquiv_val, map_mul, hD] using
      congrArg (symplecticCoordinateReindex e) hb
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
  have hEndChamberVectorNegativeAction (a : QuaternionicOrdinaryChamber s)
      (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ)
      (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :
      TauCeti.Comodule.coactComponent
          (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1)) (quaternionicFirstEndCompactTangent n m
            ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm (0, Y))))
          (chamberUntwistedTensorVector a w) =
        chamberUntwistedTensorVector a
          (detectingTensorAction (endTensorLocalHom a (0, exchangeSignLieEquiv (Fin 1) Y)) w) := by
    let Z := quaternionicFirstEndCompactTangent n m
      ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm (0, Y))
    have hZ : quaternionicCompactProductDefiningLieEquiv (n + 1 + m) (n + 1) Z =
        (0, quaternionicFirstEndNegativeCompactHom n Y) := by
      exact (hFirstEndCompactPair 0 Y).trans (Prod.ext (quaternionicFirstEndPositiveCompactHom n m).map_zero rfl)
    let P := symplecticCoordinateLieEquiv (positiveChamberPermutation a)
    let Q := symplecticCoordinateLieEquiv a.1
    have hp : P.symm 0 = endTensorPositiveBlocks a (0, 0) :=
      P.symm.map_zero.trans (endTensorPositiveBlocks a).map_zero.symm
    have hn : Q.symm (quaternionicFirstEndNegativeCompactHom n Y) =
        endTensorNegativeBlocks a (Y, 0) :=
      (congrArg Q.symm (hEndTensorNegativePermutation a Y).symm).trans (Q.symm_apply_apply _)
    have hpair : chamberPullbackCompact a (quaternionicCompactProductDefiningLieEquiv (n + 1 + m) (n + 1) Z) =
        endTensorLocalHom a (0, exchangeSignLieEquiv (Fin 1) Y) :=
      (congrArg (chamberPullbackCompact a) hZ).trans
        (Prod.ext hp ((congrArg (exchangeSignLieEquiv (Fin s)) hn).trans (hEndTensorNegativeSign a Y)))
    have ht := hChamberTensorTangent a
    dsimp only [globalCoordinates, s] at ht
    have hw := ht Z w
    exact hw.trans (congrArg (fun B ↦ chamberUntwistedTensorVector a (detectingTensorAction B w)) hpair)
  have hEndTensorLocalHomInjective (a : QuaternionicOrdinaryChamber s) :
      Function.Injective (endTensorLocalHom a) := by
    intro X Y h
    have hp : (X.1, (0 : LieAlgebra.Symplectic.sp (Fin n) ℂ)) = (Y.1, 0) := ((symplecticCoordinateLieEquiv
      ((quaternionicFirstEndPositiveIndices n m).trans (positiveChamberPermutation a).symm)).injective.comp
        (quaternionicCompactBlockLieHom_injective (Fin (1 + m)) (Fin n)))
          (congrArg Prod.fst h)
    have hn : (X.2, (0 : LieAlgebra.Symplectic.sp (Fin n) ℂ)) = (Y.2, 0) := ((symplecticCoordinateLieEquiv
      ((quaternionicFirstEndNegativeIndices n).trans a.1.symm)).injective.comp
        (quaternionicCompactBlockLieHom_injective (Fin 1) (Fin n)))
          (congrArg Prod.snd h)
    exact Prod.ext (Prod.mk.inj hp).1 (Prod.mk.inj hn).1
  let endTensorLocalEquiv (a : QuaternionicOrdinaryChamber s) :
      (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ × LieAlgebra.Symplectic.sp (Fin 1) ℂ) ≃ₗ⁅ℂ⁆
        endTensorLocalLie a :=
    LieEquiv.ofBijective (endTensorLocalHom a).rangeRestrict
      ⟨(fun _ _ h ↦ hEndTensorLocalHomInjective a (congrArg Subtype.val h)),
        (endTensorLocalHom a).surjective_rangeRestrict⟩
  let endPositiveStandardEquiv : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ ≃ₗ⁅ℂ⁆
      LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ :=
    symplecticCoordinateLieEquiv (finCongr (Nat.add_comm m 1))
  have hEndTensorBlockCommutes (a : QuaternionicOrdinaryChamber s)
      (X : LieAlgebra.Symplectic.sp (Fin n) ℂ × LieAlgebra.Symplectic.sp (Fin n) ℂ)
      (Y : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ × LieAlgebra.Symplectic.sp (Fin 1) ℂ) :
      ⁅endTensorComplementHom a X, endTensorLocalHom a Y⁆ = 0 := by
    apply Prod.ext
    · change ⁅endTensorPositiveBlocks a (0, X.1), endTensorPositiveBlocks a (Y.1, 0)⁆ = 0
      rw [← LieHom.map_lie]
      have hz : ⁅((0 : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ), X.1), (Y.1, (0 : LieAlgebra.Symplectic.sp (Fin n) ℂ))⁆ =
          (0 : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ × LieAlgebra.Symplectic.sp (Fin n) ℂ) :=
        Prod.ext (zero_lie Y.1) (lie_zero X.1)
      rw [hz, map_zero]
    · change ⁅endTensorNegativeBlocks a (0, X.2), endTensorNegativeBlocks a (Y.2, 0)⁆ = 0
      rw [← LieHom.map_lie]
      have hz : ⁅((0 : LieAlgebra.Symplectic.sp (Fin 1) ℂ), X.2), (Y.2, (0 : LieAlgebra.Symplectic.sp (Fin n) ℂ))⁆ =
          (0 : LieAlgebra.Symplectic.sp (Fin 1) ℂ × LieAlgebra.Symplectic.sp (Fin n) ℂ) :=
        Prod.ext (zero_lie Y.2) (lie_zero X.2)
      rw [hz, map_zero]
  have hEndTensorLocalHomAdjoint (a : QuaternionicOrdinaryChamber s)
      (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ × LieAlgebra.Symplectic.sp (Fin 1) ℂ) :
      (compactSymplecticAdjoint (endTensorLocalHom a X).1,
        compactSymplecticAdjoint (endTensorLocalHom a X).2) =
          endTensorLocalHom a (compactSymplecticAdjoint X.1, compactSymplecticAdjoint X.2) := by
    have ha {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
        (e : I ⊕ Fin n ≃ K) (Z : LieAlgebra.Symplectic.sp I ℂ) :
        compactSymplecticAdjoint (symplecticCoordinateLieEquiv e
          (quaternionicCompactBlockLieHom I (Fin n) (Z, 0))) =
        symplecticCoordinateLieEquiv e
          (quaternionicCompactBlockLieHom I (Fin n) (compactSymplecticAdjoint Z, 0)) := by
      have hz : compactSymplecticAdjoint (0 : LieAlgebra.Symplectic.sp (Fin n) ℂ) = 0 := by
        apply Subtype.ext
        exact Matrix.conjTranspose_zero
      rw [symplecticCoordinateLieEquiv_adjoint, quaternionicCompactBlockLieHom_adjoint, hz]
    exact Prod.ext
      (ha ((quaternionicFirstEndPositiveIndices n m).trans (positiveChamberPermutation a).symm) X.1)
      (ha ((quaternionicFirstEndNegativeIndices n).trans a.1.symm) X.2)
  let endTensorLocalAdjoint (a : QuaternionicOrdinaryChamber s)
      (X : endTensorLocalLie a) : endTensorLocalLie a :=
    ⟨(compactSymplecticAdjoint X.val.1, compactSymplecticAdjoint X.val.2), by
      obtain ⟨Y, hY⟩ := X.property
      exact ⟨(compactSymplecticAdjoint Y.1, compactSymplecticAdjoint Y.2),
        (hEndTensorLocalHomAdjoint a Y).symm.trans
          (congrArg (fun Z ↦ (compactSymplecticAdjoint Z.1, compactSymplecticAdjoint Z.2)) hY)⟩⟩
  have hEndComplementSingleBlock
      {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      [Fintype K] [DecidableEq K] (e : I ⊕ J ≃ K) (j : J) :
      symplecticCoordinateLieEquiv e (quaternionicCompactBlockLieHom I J
          (0, (minusculeDiagonal (Pi.single j (1 : ℂ))).val)) =
        (minusculeDiagonal (Pi.single (e (.inr j)) (1 : ℂ))).val := by
    have hz : (minusculeDiagonal (0 : I → ℂ)).val = 0 := by
      change symplecticLevi (Matrix.diagonal (0 : I → ℂ)) = 0
      rw [Matrix.diagonal_zero', map_zero]
    rw [← hz, quaternionicCompactBlocks_diagonal, symplecticCoordinateLieEquiv_diagonal]
    apply congrArg (fun d ↦ (minusculeDiagonal d).val)
    funext k
    obtain ⟨k, rfl⟩ := e.surjective k
    cases k <;> simp [Pi.single_apply, e.injective.eq_iff]
  have hSymplecticCoordinateDiagonalSingle
      {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      (e : I ≃ J) (j : I) :
      symplecticCoordinateLieEquiv e (minusculeDiagonal (Pi.single j (1 : ℂ))).val =
        (minusculeDiagonal (Pi.single (e j) (1 : ℂ))).val := by
    rw [symplecticCoordinateLieEquiv_diagonal]
    apply congrArg (fun d ↦ (minusculeDiagonal d).val)
    funext k
    obtain ⟨k, rfl⟩ := e.surjective k
    simp [Pi.single_apply, e.injective.eq_iff]
  have hSymplecticCoordinateLine
      {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      (e : I ≃ J) (i : I) (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
      symplecticCoordinateLieEquiv e (minusculeLineLieHom i X) =
        minusculeLineLieHom (e i) X := by
    have hb (k : Fin 3) : symplecticCoordinateLieEquiv e
          (minusculeLineLieHom i (TauCeti.slFinTwoBasis ℂ k)) =
        minusculeLineLieHom (e i) (TauCeti.slFinTwoBasis ℂ k) := by
      rw [minusculeLineLieHom_basis, minusculeLineLieHom_basis]
      fin_cases k <;> apply Subtype.ext
      all_goals
        rw [symplecticCoordinateLieEquiv_val]
        ext (u | u) (v | v)
      all_goals
        obtain ⟨u, rfl⟩ := e.surjective u
        obtain ⟨v, rfl⟩ := e.surjective v
        simp [symplecticCoordinateReindex, Matrix.reindexAlgEquiv,
          Matrix.reindex_apply, minusculeLongRoot, minusculeNegativeLongRoot,
          minusculeDiagonal, symplecticUpper, symmetricRoot, symplecticLevi,
          symplecticLeviMatrix, Matrix.fromBlocks, Matrix.single_apply,
          Matrix.diagonal_apply, Pi.single_apply, e.injective.eq_iff]
    let L := (symplecticCoordinateLieEquiv e).toLinearMap.comp
      (minusculeLineLieHom i).toLinearMap
    have he : L = (minusculeLineLieHom (e i)).toLinearMap :=
      (TauCeti.slFinTwoBasis ℂ).ext hb
    exact LinearMap.congr_fun he X
  have hSymplecticFirstBlockLine
      {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      (i : I) (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
      quaternionicCompactBlockLieHom I J (minusculeLineLieHom i X, 0) =
        minusculeLineLieHom (.inl i : I ⊕ J) X := by
    have hb (k : Fin 3) : quaternionicCompactBlockLieHom I J
          (minusculeLineLieHom i (TauCeti.slFinTwoBasis ℂ k), 0) =
        minusculeLineLieHom (.inl i : I ⊕ J) (TauCeti.slFinTwoBasis ℂ k) := by
      rw [minusculeLineLieHom_basis, minusculeLineLieHom_basis]
      fin_cases k <;> apply Subtype.ext
      all_goals
        ext ((u | u) | (v | v)) ((w | w) | (z | z)) <;>
          simp [quaternionicCompactBlockLieHom, quaternionicCompactBlockCoordinates,
            Matrix.reindexAlgEquiv, Matrix.reindex_apply, minusculeLongRoot,
            minusculeNegativeLongRoot, minusculeDiagonal, symplecticUpper,
            symmetricRoot, symplecticLevi, symplecticLeviMatrix, Matrix.fromBlocks,
            Matrix.single_apply, Matrix.diagonal_apply, Pi.single_apply]
    let L := (quaternionicCompactBlockLieHom I J).toLinearMap.comp
      ((minusculeLineLieHom i).toLinearMap.prod
        (0 : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] LieAlgebra.Symplectic.sp J ℂ))
    have he : L = (minusculeLineLieHom (.inl i : I ⊕ J)).toLinearMap := by
      apply (TauCeti.slFinTwoBasis ℂ).ext
      exact hb
    exact LinearMap.congr_fun he X
  have hEndLocalPairedLine (a : QuaternionicOrdinaryChamber s)
      (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
      endTensorLocalHom a
          (endPositiveStandardEquiv (minusculeLineLieHom (0 : Fin (m + 1)) X),
            minusculeLineLieHom (0 : Fin 1) X) =
        (minusculeLineLieHom ((a.1.symm 0).castAdd m) X,
          minusculeLineLieHom (a.1.symm 0) X) := by
    apply Prod.ext
    · change symplecticCoordinateLieEquiv
        ((quaternionicFirstEndPositiveIndices n m).trans (positiveChamberPermutation a).symm)
          (quaternionicCompactBlockLieHom (Fin (1 + m)) (Fin n)
            (symplecticCoordinateLieEquiv (finCongr (Nat.add_comm m 1))
              (minusculeLineLieHom (0 : Fin (m + 1)) X), 0)) = _
      rw [hSymplecticCoordinateLine, hSymplecticFirstBlockLine, hSymplecticCoordinateLine]
      apply congrArg (fun i ↦ minusculeLineLieHom i X)
      change (positiveChamberPermutation a).symm
        (quaternionicFirstEndPositiveIndices n m (.inl 0)) = (a.1.symm 0).castAdd m
      rw [quaternionicFirstEndPositiveIndices_first]
      apply (positiveChamberPermutation a).injective
      rw [Equiv.apply_symm_apply, hPositiveChamberPermutationLine, Equiv.apply_symm_apply]
      exact Fin.ext rfl
    · change symplecticCoordinateLieEquiv
        ((quaternionicFirstEndNegativeIndices n).trans a.1.symm)
          (quaternionicCompactBlockLieHom (Fin 1) (Fin n)
            (minusculeLineLieHom (0 : Fin 1) X, 0)) = _
      rw [hSymplecticFirstBlockLine, hSymplecticCoordinateLine]
      apply congrArg (fun i ↦ minusculeLineLieHom i X)
      change a.1.symm (quaternionicFirstEndNegativeIndices n (.inl 0)) = a.1.symm 0
      rw [quaternionicFirstEndNegativeIndices_first]
  have hEndFirstSingleBlock
      {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      [Fintype K] [DecidableEq K] (e : I ⊕ J ≃ K) (j : I) :
      symplecticCoordinateLieEquiv e (quaternionicCompactBlockLieHom I J
          ((minusculeDiagonal (Pi.single j (1 : ℂ))).val, 0)) =
        (minusculeDiagonal (Pi.single (e (.inl j)) (1 : ℂ))).val := by
    have hz : (minusculeDiagonal (0 : J → ℂ)).val = 0 := by
      change symplecticLevi (Matrix.diagonal (0 : J → ℂ)) = 0
      rw [Matrix.diagonal_zero', map_zero]
    rw [← hz, quaternionicCompactBlocks_diagonal, symplecticCoordinateLieEquiv_diagonal]
    apply congrArg (fun d ↦ (minusculeDiagonal d).val)
    funext k
    obtain ⟨k, rfl⟩ := e.surjective k
    cases k <;> simp [Pi.single_apply, e.injective.eq_iff]
  have hEndResidualCartanOriginal (a : QuaternionicOrdinaryChamber s) (j : Fin m) :
      endTensorLocalHom a
          (endPositiveStandardEquiv (minusculeDiagonal (Pi.single j.succ (1 : ℂ))).val, 0) =
        ((minusculeDiagonal (Pi.single (j.natAdd s) (1 : ℂ))).val, 0) := by
    have he : (finCongr (Nat.add_comm m 1)) j.succ = j.natAdd 1 := by
      apply Fin.ext
      change j.val + 1 = 1 + j.val
      omega
    have hpositive :
        endTensorPositiveBlocks a
          (endPositiveStandardEquiv (minusculeDiagonal (Pi.single j.succ (1 : ℂ))).val, 0) =
          (minusculeDiagonal (Pi.single (j.natAdd s) (1 : ℂ))).val := by
      change symplecticCoordinateLieEquiv
        ((quaternionicFirstEndPositiveIndices n m).trans (positiveChamberPermutation a).symm)
          (quaternionicCompactBlockLieHom (Fin (1 + m)) (Fin n)
            (symplecticCoordinateLieEquiv (finCongr (Nat.add_comm m 1))
              (minusculeDiagonal (Pi.single j.succ (1 : ℂ))).val, 0)) = _
      rw [hSymplecticCoordinateDiagonalSingle, he, hEndFirstSingleBlock]
      have hind : ((quaternionicFirstEndPositiveIndices n m).trans
          (positiveChamberPermutation a).symm) (.inl (j.natAdd 1)) = j.natAdd s := by
        change (positiveChamberPermutation a).symm
          (quaternionicFirstEndPositiveIndices n m (.inl (j.natAdd 1))) = _
        rw [quaternionicFirstEndPositiveIndices_residual]
        exact (positiveChamberPermutation a).injective
          (((positiveChamberPermutation a).apply_symm_apply _).trans
            (hPositiveChamberPermutationResidual a j).symm)
      rw [hind]
    rw [hEndTensorLocalPositivePair, hpositive]
  have hEndFrobeniusResidualCartan (a : QuaternionicOrdinaryChamber s) :
      letI := (chamberFamily t.val a).coaction
      ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V)
        (j : Fin m) (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)),
        endTensorFrobeniusMap a f
          (detectingTensorAction (endTensorLocalHom a
            (endPositiveStandardEquiv (minusculeDiagonal (Pi.single j.succ (1 : ℂ))).val, 0)) w) = 0 := by
    letI := (chamberFamily t.val a).coaction
    intro f j w
    rw [hEndResidualCartanOriginal, hTensorPositiveAction]
    have h := hChamberTensorResidualLine a f j (TauCeti.slFinTwoBasis ℂ 2) w
    rw [minusculeLineLieHom_basis] at h
    exact (congrArg (endCoefficientProjection a) h).trans (map_zero _)
  let endDefiningLine : (ℂ × ℂ) →ₗ[ℂ] (Fin (m + 1) ⊕ Fin (m + 1) → ℂ) :=
    (LinearMap.toSpanSingleton ℂ _ (Pi.single (.inl (0 : Fin (m + 1))) 1)).comp
        (LinearMap.fst ℂ ℂ ℂ) +
      (LinearMap.toSpanSingleton ℂ _ (Pi.single (.inr (0 : Fin (m + 1))) 1)).comp
        (LinearMap.snd ℂ ℂ ℂ)
  have hEndDefiningLinePositive : endDefiningLine ((1, 0) : ℂ × ℂ) =
      Pi.single (.inl (0 : Fin (m + 1))) 1 := by simp [endDefiningLine]
  have hEndDefiningLineNegative : endDefiningLine ((0, 1) : ℂ × ℂ) =
      Pi.single (.inr (0 : Fin (m + 1))) 1 := by simp [endDefiningLine]
  have hEndDefiningLineAction (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (v : ℂ × ℂ) :
      endDefiningLine (quaternionicCompactLineDefiningLieAction X v) =
        minusculeDefiningLieHom (minusculeLineLieHom (0 : Fin (m + 1)) X)
          (endDefiningLine v) := by
    have hsmall (Y : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
        quaternionicCompactLineDefiningLieAction Y v =
          symplecticLinePairAction (minusculeLineLieHom (0 : Fin 1) Y).val v := by
      letI := quaternionicCompactLineDefining
      change TauCeti.Comodule.coactComponent
        (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 1)
          (quaternionicCompactLineTangentHom Y)) v = _
      rw [quaternionicCompactLineDefining_differential]
      change symplecticLinePairAction
        ((quaternionicCompactDefiningLieEquiv 1)
          ((quaternionicCompactDefiningLieEquiv 1).symm
            (minusculeLineLieHom (0 : Fin 1) Y))).val v = _
      rw [LieEquiv.apply_symm_apply]
    have hb (k : Fin 3) :
        endDefiningLine (quaternionicCompactLineDefiningLieAction (TauCeti.slFinTwoBasis ℂ k) v) =
          minusculeDefiningLieHom
            (minusculeLineLieHom (0 : Fin (m + 1)) (TauCeti.slFinTwoBasis ℂ k))
            (endDefiningLine v) := by
      rw [hsmall, minusculeLineLieHom_basis, minusculeLineLieHom_basis]
      fin_cases k <;> ext (j | j)
      all_goals
        by_cases hj : j = 0 <;>
          simp [endDefiningLine, symplecticLinePairAction, minusculeDefiningLieHom,
            minusculeLongRoot, minusculeNegativeLongRoot, minusculeDiagonal,
            symplecticUpper, symmetricRoot, symplecticLevi, symplecticLeviMatrix,
            Matrix.fromBlocks, Matrix.single_apply, Matrix.diagonal_apply,
            Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.single_apply, hj, eq_comm]
    rw [← (TauCeti.slFinTwoBasis ℂ).sum_repr X]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    exact Finset.sum_congr rfl (fun k _ ↦ congrArg (fun z ↦ (TauCeti.slFinTwoBasis ℂ).repr X k • z) (hb k))
  have hEndFirstLineDetects {V Z : Type}
      [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
      (φ : ((Fin (m + 1) ⊕ Fin (m + 1) → ℂ) ⊗[ℂ] V) →ₗ[ℂ] Z)
      (hφ : φ ≠ 0)
      (hresidual : ∀ (j : Fin m) w,
        φ (TensorProduct.map
          (minusculeDefiningLieHom (minusculeDiagonal (Pi.single j.succ (1 : ℂ))).val)
            LinearMap.id w) = 0) :
      φ.comp (TensorProduct.map endDefiningLine LinearMap.id) ≠ 0 := by
    let U := (Fin (m + 1) ⊕ Fin (m + 1) → ℂ)
    let g := LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ
    letI : LieRingModule g U := LieRingModule.compLieHom U minusculeDefiningLieHom
    letI : LieModule ℂ g U := LieModule.compLieHom U minusculeDefiningLieHom
    intro hzero
    apply hφ
    apply TensorProduct.ext'
    intro u v
    have hpositive (j : Fin m) :
        minusculeDefiningLieHom (minusculeDiagonal (Pi.single j.succ (1 : ℂ))).val
          (Pi.single (.inl j.succ) 1) = Pi.single (.inl j.succ) 1 := by
      simpa only [minusculeSignedWeight, Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply,
        minusculeCartanCoordinate_diagonal, Pi.single_eq_same, neg_smul, one_smul] using
        minusculeDefining_weight (minusculeDiagonal (Pi.single j.succ (1 : ℂ))) (.inl j.succ)
    have hnegative (j : Fin m) :
        minusculeDefiningLieHom (minusculeDiagonal (Pi.single j.succ (1 : ℂ))).val
          (Pi.single (.inr j.succ) 1) = -Pi.single (.inr j.succ) 1 := by
      simpa only [minusculeSignedWeight, Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply,
        minusculeCartanCoordinate_diagonal, Pi.single_eq_same, neg_smul, one_smul] using
        minusculeDefining_weight (minusculeDiagonal (Pi.single j.succ (1 : ℂ))) (.inr j.succ)
    have hb (k : Fin (m + 1) ⊕ Fin (m + 1)) :
        φ ((Pi.single k 1 : U) ⊗ₜ[ℂ] v) = 0 := by
      cases k with
      | inl k =>
        cases k using Fin.cases with
        | zero =>
          have h := LinearMap.congr_fun hzero (((1, 0) : ℂ × ℂ) ⊗ₜ[ℂ] v)
          simpa only [LinearMap.comp_apply, TensorProduct.map_tmul,
            hEndDefiningLinePositive, LinearMap.id_apply, LinearMap.zero_apply] using h
        | succ j =>
          have h := hresidual j ((Pi.single (.inl j.succ) 1 : U) ⊗ₜ[ℂ] v)
          simpa only [TensorProduct.map_tmul, hpositive, LinearMap.id_apply] using h
      | inr k =>
        cases k using Fin.cases with
        | zero =>
          have h := LinearMap.congr_fun hzero (((0, 1) : ℂ × ℂ) ⊗ₜ[ℂ] v)
          simpa only [LinearMap.comp_apply, TensorProduct.map_tmul,
            hEndDefiningLineNegative, LinearMap.id_apply, LinearMap.zero_apply] using h
        | succ j =>
          have h := hresidual j ((Pi.single (.inr j.succ) 1 : U) ⊗ₜ[ℂ] v)
          have hn : -φ ((Pi.single (.inr j.succ) 1 : U) ⊗ₜ[ℂ] v) = 0 := by
            simpa only [TensorProduct.map_tmul, hnegative, LinearMap.id_apply,
              TensorProduct.neg_tmul, map_neg] using h
          exact neg_eq_zero.mp hn
    change φ (u ⊗ₜ[ℂ] v) = 0
    rw [← Finset.univ_sum_single u, TensorProduct.sum_tmul, map_sum]
    apply Finset.sum_eq_zero
    intro k _
    have hs : (Pi.single k (u k) : U) = (u k) • Pi.single k 1 := by
      simp only [← Pi.single_smul', smul_eq_mul, mul_one]
    rw [hs, ← TensorProduct.smul_tmul', map_smul, hb, smul_zero]
  let endComplementPair (a : QuaternionicOrdinaryChamber s) :=
    ∑ j ∈ Finset.univ.erase (a.1.symm (0 : Fin s)),
      ((minusculeDiagonal (Pi.single (j.castAdd m) (1 : ℂ))).val,
        (minusculeDiagonal (Pi.single j (1 : ℂ))).val)
  let endLocalTotalPair (a : QuaternionicOrdinaryChamber s) :=
    (((minusculeDiagonal (fun _ : Fin (s + m) ↦ (1 : ℂ))).val,
      (minusculeDiagonal (fun _ : Fin s ↦ (1 : ℂ))).val) - endComplementPair a)
  have hEndErasedSum {V : Type} [AddCommGroup V]
      (a : QuaternionicOrdinaryChamber s) (f : Fin s → V) :
      (∑ j ∈ Finset.univ.erase (a.1.symm (0 : Fin s)), f j) =
        ∑ k : Fin n, f (a.1.symm k.succ) := by
    have he := a.1.symm.sum_comp f
    rw [Fin.sum_univ_succ] at he
    apply add_left_cancel (a := f (a.1.symm 0))
    exact (add_comm _ _).trans ((Finset.sum_erase_add _ _ (Finset.mem_univ _)).trans he.symm)
  have hEndDiagonalSum {I : Type} [Fintype I] [DecidableEq I] :
      (∑ i : I, (minusculeDiagonal (Pi.single i (1 : ℂ))).val) =
        (minusculeDiagonal (fun _ : I ↦ (1 : ℂ))).val := by
    change (∑ i : I, symplecticLevi (Matrix.diagonal (Pi.single i (1 : ℂ)))) =
      symplecticLevi (Matrix.diagonal (fun _ : I ↦ (1 : ℂ)))
    rw [← map_sum]
    apply congrArg symplecticLevi
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.sum_apply, Matrix.diagonal_apply, Pi.single_apply]
    · simp [Matrix.sum_apply, Matrix.diagonal_apply, hij]
  have hEndComplementFullBlock (a : QuaternionicOrdinaryChamber s) :
      endComplementPair a = endTensorComplementHom a
        ((minusculeDiagonal (fun _ : Fin n ↦ (1 : ℂ))).val,
          (minusculeDiagonal (fun _ : Fin n ↦ (1 : ℂ))).val) := by
    have hsingle (k : Fin n) :
        ((minusculeDiagonal (Pi.single ((a.1.symm k.succ).castAdd m) (1 : ℂ))).val,
          (minusculeDiagonal (Pi.single (a.1.symm k.succ) (1 : ℂ))).val) =
            endTensorComplementHom a
              ((minusculeDiagonal (Pi.single k (1 : ℂ))).val,
                (minusculeDiagonal (Pi.single k (1 : ℂ))).val) := by
      have hp : ((quaternionicFirstEndPositiveIndices n m).trans
          (positiveChamberPermutation a).symm) (.inr k) = (a.1.symm k.succ).castAdd m := by
        change (positiveChamberPermutation a).symm
          (quaternionicFirstEndPositiveIndices n m (.inr k)) = _
        apply (positiveChamberPermutation a).injective
        rw [Equiv.apply_symm_apply, quaternionicFirstEndPositiveIndices_complement,
          hPositiveChamberPermutationLine, Equiv.apply_symm_apply]
      have hn : ((quaternionicFirstEndNegativeIndices n).trans a.1.symm) (.inr k) =
          a.1.symm k.succ := by
        change a.1.symm (quaternionicFirstEndNegativeIndices n (.inr k)) = _
        rw [quaternionicFirstEndNegativeIndices_complement]
      apply Prod.ext
      · exact ((hEndComplementSingleBlock ((quaternionicFirstEndPositiveIndices n m).trans
          (positiveChamberPermutation a).symm) k).trans
            (congrArg (fun u ↦ (minusculeDiagonal (Pi.single u (1 : ℂ))).val) hp)).symm
      · exact ((hEndComplementSingleBlock ((quaternionicFirstEndNegativeIndices n).trans a.1.symm) k).trans
          (congrArg (fun u ↦ (minusculeDiagonal (Pi.single u (1 : ℂ))).val) hn)).symm
    change (∑ j ∈ Finset.univ.erase (a.1.symm (0 : Fin s)),
      ((minusculeDiagonal (Pi.single (j.castAdd m) (1 : ℂ))).val,
        (minusculeDiagonal (Pi.single j (1 : ℂ))).val)) = _
    rw [hEndErasedSum]
    simp_rw [hsingle]
    rw [← map_sum]
    congr 1
    apply Prod.ext <;> simp only [Prod.fst_sum, Prod.snd_sum, hEndDiagonalSum]
  have hEndComplementCommutes (a : QuaternionicOrdinaryChamber s)
      (X : endTensorLocalLie a) : ⁅endComplementPair a, X.val⁆ = 0 := by
    obtain ⟨Y, hY⟩ := X.property
    rw [hEndComplementFullBlock, ← hY]
    exact hEndTensorBlockCommutes a _ Y
  have hEndFullCartanBlocks (a : QuaternionicOrdinaryChamber s) :
      endTensorLocalHom a
          ((minusculeDiagonal (fun _ : Fin (1 + m) ↦ (1 : ℂ))).val,
            (minusculeDiagonal (fun _ : Fin 1 ↦ (1 : ℂ))).val) +
        endTensorComplementHom a
          ((minusculeDiagonal (fun _ : Fin n ↦ (1 : ℂ))).val,
            (minusculeDiagonal (fun _ : Fin n ↦ (1 : ℂ))).val) =
          ((minusculeDiagonal (fun _ : Fin (s + m) ↦ (1 : ℂ))).val,
            (minusculeDiagonal (fun _ : Fin s ↦ (1 : ℂ))).val) := by
    have total {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
        [Fintype K] [DecidableEq K] (e : I ⊕ J ≃ K) :
        symplecticCoordinateLieEquiv e (quaternionicCompactBlockLieHom I J
          ((minusculeDiagonal (fun _ : I ↦ (1 : ℂ))).val, 0)) +
        symplecticCoordinateLieEquiv e (quaternionicCompactBlockLieHom I J
          (0, (minusculeDiagonal (fun _ : J ↦ (1 : ℂ))).val)) =
        (minusculeDiagonal (fun _ : K ↦ (1 : ℂ))).val := by
      rw [← map_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add,
        quaternionicCompactBlocks_diagonal, symplecticCoordinateLieEquiv_diagonal]
      apply congrArg (fun d ↦ (minusculeDiagonal d).val)
      funext j
      cases e.symm j <;> rfl
    exact Prod.ext
      (total ((quaternionicFirstEndPositiveIndices n m).trans (positiveChamberPermutation a).symm))
      (total ((quaternionicFirstEndNegativeIndices n).trans a.1.symm))
  have hEndLocalTotalOriginal (a : QuaternionicOrdinaryChamber s) :
      endLocalTotalPair a = endTensorLocalHom a
        ((minusculeDiagonal (fun _ : Fin (1 + m) ↦ (1 : ℂ))).val,
          (minusculeDiagonal (fun _ : Fin 1 ↦ (1 : ℂ))).val) := by
    change _ - endComplementPair a = _
    apply sub_eq_iff_eq_add.mpr
    rw [hEndComplementFullBlock]
    exact (hEndFullCartanBlocks a).symm
  have hEndPositiveTotalCubic (a : QuaternionicOrdinaryChamber s) :
      let X := endTensorPositiveBlocks a
        ((minusculeDiagonal (fun _ : Fin (1 + m) ↦ (1 : ℂ))).val, 0)
      X.val * X.val * X.val = X.val := by
    intro X
    let C := symplecticCoordinateReindex (S := ℂ) ((quaternionicFirstEndPositiveIndices n m).trans
      (positiveChamberPermutation a).symm)
    let B := quaternionicCompactBlockCoordinates (Fin (1 + m)) (Fin n)
    let H := (minusculeDiagonal (fun _ : Fin (1 + m) ↦ (1 : ℂ))).val
    let M := Matrix.fromBlocks H.val 0 0
      (0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    change C (B.symm M) * C (B.symm M) * C (B.symm M) = C (B.symm M)
    rw [← map_mul, ← map_mul]
    apply congrArg C
    rw [← map_mul, ← map_mul]
    apply congrArg B.symm
    have hdiagonal : Matrix.diagonal (fun _ : Fin (1 + m) ↦ (1 : ℂ)) = 1 := by
      ext i j
      simp [Matrix.diagonal_apply, Matrix.one_apply]
    simp [M, H, minusculeDiagonal, symplecticLevi, symplecticLeviMatrix,
      hdiagonal, Matrix.fromBlocks_multiply]
  have hFullTensorWeights (a : QuaternionicOrdinaryChamber s) :
      letI := (chamberFamily t.val a).coaction
      ∀ f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V,
        f ≠ 0 →
        ∃ w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ),
          w ≠ 0 ∧ chamberTensorFrobeniusMap a f w = quaternionicResidualCoefficientHighest lam ∧
            (∀ i : Fin s, detectingTensorAction
              ((minusculeDiagonal (Pi.single (i.castAdd m) 1)).val,
                (minusculeDiagonal (Pi.single i 1)).val) w = (lam i : ℂ) • w) ∧
            ∀ j : Fin m, detectingTensorAction
              ((minusculeDiagonal (Pi.single (j.natAdd s) 1)).val, 0) w = 0 := by
    letI := (chamberFamily t.val a).coaction
    intro f hf
    have hφ : originalChamberFrobeniusMap a f ≠ 0 :=
      (hOriginalChamberFrobenius a f).choose_spec.2 hf
    obtain ⟨w, hw, hFw, ho, hr⟩ := quaternionicUntwistedTensorMap_lift_full_weights s m
      detectingPositive detectingNegative τ ⟨detectingTensor, hDetectingTensor⟩ lam
      (originalChamberFrobeniusMap a f) hφ
    have ho' (i : Fin s) :
        detectingTensorAction ((minusculeDiagonal (Pi.single (i.castAdd m) 1)).val,
          (minusculeDiagonal (Pi.single i 1)).val) w = (lam i : ℂ) • w := by
      change TensorProduct.map (quaternionicCompactMatrixAction (s + m) detectingPositive.action
          (minusculeDiagonal (Pi.single (i.castAdd m) 1)).val) LinearMap.id w +
        TensorProduct.map LinearMap.id (quaternionicCompactMatrixAction s detectingNegative.action
          (minusculeDiagonal (Pi.single i 1)).val) w = _
      exact ho i
    have hr' (j : Fin m) :
        detectingTensorAction ((minusculeDiagonal (Pi.single (j.natAdd s) 1)).val, 0) w = 0 := by
      change TensorProduct.map (quaternionicCompactMatrixAction (s + m) detectingPositive.action
          (minusculeDiagonal (Pi.single (j.natAdd s) 1)).val) LinearMap.id w +
        TensorProduct.map LinearMap.id (quaternionicCompactMatrixAction s detectingNegative.action 0) w = 0
      simpa using hr j
    exact ⟨w, hw, hFw, ho', hr'⟩
  have hEndTensorHighest (a : QuaternionicOrdinaryChamber s) :
      letI := (chamberFamily t.val a).coaction
      ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V),
        f ≠ 0 →
        ∃ w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ),
          w ≠ 0 ∧ endTensorFrobeniusMap a f w =
              quaternionicLineComplexHighest (quaternionicChamberDegrees a lam 0) ∧
            detectingTensorAction (endComplementPair a) w =
              ((∑ j ∈ Finset.univ.erase (a.1.symm (0 : Fin s)), lam j : ℕ) : ℂ) • w := by
    letI := (chamberFamily t.val a).coaction
    intro f hf
    obtain ⟨w, hw, hFw, ho, _⟩ := hFullTensorWeights a f hf
    refine ⟨w, hw, ?_, ?_⟩
    · change endCoefficientProjection a (chamberTensorFrobeniusMap a f w) = _
      rw [hFw, hEndCoefficientProjectionHighest]
    · simp only [endComplementPair, map_sum, LinearMap.sum_apply, ho,
        ← Finset.sum_smul, Nat.cast_sum]
  have hEndTensorOriginalEvaluation (a : QuaternionicOrdinaryChamber s) :
      letI := (chamberFamily t.val a).coaction
      ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V)
        (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)),
        endTensorFrobeniusMap a f w =
          endCoefficientProjection a
            (quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a
              (f (chamberUntwistedTensorVector a w))) := by
    letI := (chamberFamily t.val a).coaction
    intro f w
    exact congrArg (endCoefficientProjection a) (hChamberTensorOriginalEvaluation a f w)
  have hChamberTensorHighest (a : QuaternionicOrdinaryChamber s) :
      letI := (chamberFamily t.val a).coaction
      ∀ f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V,
        f ≠ 0 →
        ∃ w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ),
          w ≠ 0 ∧ chamberTensorFrobeniusMap a f w = quaternionicResidualCoefficientHighest lam ∧
            ∀ e : Fin 2 ↪ Fin s,
              detectingTensorAction (exchangePlaneComplementTotal (e.trans (Fin.castAddEmb m)),
                exchangePlaneComplementTotal e) w =
                  ((∑ j : ExchangePlaneComplement e, lam j.val : ℕ) : ℂ) • w := by
    letI := (chamberFamily t.val a).coaction
    intro f hf
    obtain ⟨w, hw, hFw, ho', hr'⟩ := hFullTensorWeights a f hf
    refine ⟨w, hw, hFw, fun e ↦ ?_⟩
    simpa only [Nat.cast_sum] using
      exchangePlane_complement_weight_of_full_coordinate_weights s m detectingTensorAction e
        (fun i ↦ (lam i : ℂ)) w ho' hr'
  have hExchangeChamberData (a : QuaternionicOrdinaryChamber s) (e : Fin 2 ↪ Fin s) :
      quaternionicChamberDegrees (quaternionicExchangeChamber s e a) lam =
          (fun j ↦ quaternionicChamberDegrees a lam (Equiv.swap (e 0) (e 1) j)) ∧
        quaternionicChamberExponents (quaternionicExchangeChamber s e a) (F.exponentsAt t.val) =
          (fun j ↦ quaternionicChamberExponents a (F.exponentsAt t.val) (Equiv.swap (e 0) (e 1) j)) := by
    constructor <;> funext j <;>
      simp [quaternionicExchangeChamber, quaternionicChamberDegrees, quaternionicChamberExponents]
  have hCoefficientOne {l : Type} [LieRing l] [LieAlgebra ℂ l]
      (i : l →ₗ⁅ℂ⁆ g) (a : QuaternionicOrdinaryChamber s) (z : (chamberFamily t.val a).V) :
      quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a i z 1 =
        quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a z := by
    let r := (chamberFamily t.val a).action.comp i
    exact congrArg (quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a)
      (LinearMap.congr_fun (map_one (lift ℂ r)) z)
  have hCoefficientRight {l : Type} [LieRing l] [LieAlgebra ℂ l]
      (i : l →ₗ⁅ℂ⁆ g) (a : QuaternionicOrdinaryChamber s)
      (X : l) (z : (chamberFamily t.val a).V) (D : UniversalEnvelopingAlgebra ℂ l) :
      quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a i
          ((chamberFamily t.val a).action (i X) z) D =
        quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a i z
          (D * UniversalEnvelopingAlgebra.ι ℂ X) := by
    let r := (chamberFamily t.val a).action.comp i
    have h := (map_mul (lift ℂ r) D (UniversalEnvelopingAlgebra.ι ℂ X)).trans
      (congrArg (fun A ↦ lift ℂ r D * A) (UniversalEnvelopingAlgebra.lift_ι_apply ℂ r X))
    exact congrArg (quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a)
      (LinearMap.congr_fun h.symm z)
  have hCoefficientEnveloping {l : Type} [LieRing l] [LieAlgebra ℂ l]
      (j : l →ₗ⁅ℂ⁆ g) (a : QuaternionicOrdinaryChamber s)
      (q D : UniversalEnvelopingAlgebra ℂ l) (z : (chamberFamily t.val a).V) :
      quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a j
          ((lift ℂ ((chamberFamily t.val a).action.comp j) q) z) D =
        quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a j z (D * q) := by
    let r := (chamberFamily t.val a).action.comp j
    exact congrArg (quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a)
      (LinearMap.congr_fun (map_mul (lift ℂ r) D q).symm z)
  have hCoefficientCompactInjective {V l : Type}
      [AddCommGroup V] [Module ℂ V] [LieRing l] [LieAlgebra ℂ l]
      (i : l →ₗ⁅ℂ⁆ g) (a : QuaternionicOrdinaryChamber s)
      (c : TauCeti.Comodule ℂ globalCoordinates V) :
      letI := c
      letI := (chamberFamily t.val a).coaction
      ∀ (f g : TauCeti.Comodule.Hom ℂ globalCoordinates V (chamberFamily t.val a).V),
        (∀ z, quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a i (f z) =
          quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a i (g z)) →
        f = g := by
    letI := c
    letI := (chamberFamily t.val a).coaction
    intro f g he
    apply hChamberEvaluationInjective t a c f g
    intro z
    exact (hCoefficientOne i a (f z)).symm.trans
      ((LinearMap.congr_fun (he z) 1).trans
        (hCoefficientOne i a (g z)))
  have hImageEvaluation {U V W Z : Type}
      [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
      [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
      (R : U →ₗ[ℂ] W) (T : V →ₗ[ℂ] Z) (A : U →ₗ[ℂ] V)
      (h : R.ker ≤ (T.rangeRestrict.comp A).ker) (z : U) :
      ((R.ker.liftQ (T.rangeRestrict.comp A) h).comp R.quotKerEquivRange.symm.toLinearMap)
        ⟨R z, R.mem_range_self z⟩ = ⟨T (A z), T.mem_range_self _⟩ :=
    congrArg (R.ker.liftQ (T.rangeRestrict.comp A) h)
      (R.quotKerEquivRange_symm_apply_image z (R.mem_range_self z))
  have hRestrictionOperatorEvaluation {l : Type} [LieRing l] [LieAlgebra ℂ l]
      (i : l →ₗ⁅ℂ⁆ g) (a b : QuaternionicOrdinaryChamber s) (h : KS.regular t.val a b)
      (hlocal : (quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a i).ker ≤
        ((quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val b i).comp
          (GKModule.linearMap (KS.operator t.val a b h))).ker) :
      let R := quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a i
      let T := quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val b i
      let A := GKModule.linearMap (KS.operator t.val a b h)
      let J := quaternionicChamberRestrictionOperator s m lam F.exponentsAt t.val a b (KS.operator t.val a b h) i hlocal
      ∀ z, J ⟨R z, R.mem_range_self z⟩ = ⟨T (A z), T.mem_range_self (A z)⟩ := by
    intro R T A J z
    have hQ : R.ker ≤ (T.rangeRestrict.comp A).ker := by
      intro w hw
      exact Subtype.ext (hlocal hw)
    set_option backward.isDefEq.respectTransparency false in
    set_option backward.isDefEq.respectTransparency.types false in
    exact hImageEvaluation R T A hQ z
  have hKnappSteinEnveloping {l : Type} [LieRing l] [LieAlgebra ℂ l]
      (j : l →ₗ⁅ℂ⁆ g) (a b : QuaternionicOrdinaryChamber s) (h : KS.regular t.val a b)
      (q : UniversalEnvelopingAlgebra ℂ l) (z : (chamberFamily t.val a).V) :
      GKModule.linearMap (KS.operator t.val a b h)
          ((lift ℂ ((chamberFamily t.val a).action.comp j) q) z) =
        (lift ℂ ((chamberFamily t.val b).action.comp j) q)
          (GKModule.linearMap (KS.operator t.val a b h) z) := by
    induction q using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing z with
    | «ι» X =>
      simp only [lift_ι_apply, LieHom.comp_apply]
      exact (GKModule.morphism_intertwines (KS.operator t.val a b h)).1 (j X) z
    | algebraMap c =>
      simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one,
        LinearMap.smul_apply, Module.End.one_apply]
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
    | mul u v hu hv => simp only [map_mul, Module.End.mul_apply, hu, hv]
  have hRestrictionOperatorEnveloping {l : Type} [LieRing l] [LieAlgebra ℂ l]
      (j : l →ₗ⁅ℂ⁆ g) (a b : QuaternionicOrdinaryChamber s) (h : KS.regular t.val a b)
      (hlocal : (quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a j).ker ≤
        ((quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val b j).comp
          (GKModule.linearMap (KS.operator t.val a b h))).ker) (c : ℂ) :
      let R := quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a j
      let T := quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val b j
      let J := quaternionicChamberRestrictionOperator s m lam F.exponentsAt t.val a b
        (KS.operator t.val a b h) j hlocal
      ∀ (q D : UniversalEnvelopingAlgebra ℂ l) (z : (chamberFamily t.val a).V),
        ((c • J) ⟨R ((lift ℂ ((chamberFamily t.val a).action.comp j) q) z), R.mem_range_self _⟩).val D =
          ((c • J) ⟨R z, R.mem_range_self z⟩).val (D * q) := by
    intro R T J q D z
    let A := GKModule.linearMap (KS.operator t.val a b h)
    let u := (lift ℂ ((chamberFamily t.val a).action.comp j) q) z
    have h₁ := congrArg (fun w : T.range ↦ w.val D)
      (hRestrictionOperatorEvaluation j a b h hlocal u)
    have h₂ := congrArg (fun w : T.range ↦ w.val (D * q))
      (hRestrictionOperatorEvaluation j a b h hlocal z)
    have h₃ := congrArg (fun w ↦ T w D) (hKnappSteinEnveloping j a b h q z)
    exact congrArg (fun w ↦ c • w)
      (h₁.trans (h₃.trans ((hCoefficientEnveloping j b q D (A z)).trans h₂.symm)))
  have hRestrictionOperatorAtOne {l : Type} [LieRing l] [LieAlgebra ℂ l]
      (i : l →ₗ⁅ℂ⁆ g) (a b : QuaternionicOrdinaryChamber s) (h : KS.regular t.val a b)
      (hlocal : (quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a i).ker ≤
        ((quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val b i).comp
          (GKModule.linearMap (KS.operator t.val a b h))).ker) :
      let R := quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a i
      let T := quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val b i
      let A := GKModule.linearMap (KS.operator t.val a b h)
      let J := quaternionicChamberRestrictionOperator s m lam F.exponentsAt t.val a b (KS.operator t.val a b h) i hlocal
      ∀ z, (J ⟨R z, R.mem_range_self z⟩).val 1 =
        quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) b (A z) := by
    intro R T A J z
    exact (congrArg (fun f : T.range ↦ f.val 1)
      (hRestrictionOperatorEvaluation i a b h hlocal z)).trans (hCoefficientOne i b (A z))
  have hRestrictionOperatorScaledEvaluation {l : Type} [LieRing l] [LieAlgebra ℂ l]
      (i : l →ₗ⁅ℂ⁆ g) (a b : QuaternionicOrdinaryChamber s) (h : KS.regular t.val a b)
      (hlocal : (quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a i).ker ≤
        ((quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val b i).comp
          (GKModule.linearMap (KS.operator t.val a b h))).ker) (c : ℂ) :
      let R := quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a i
      let T := quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val b i
      let A := GKModule.linearMap (KS.operator t.val a b h)
      let J := quaternionicChamberRestrictionOperator s m lam F.exponentsAt t.val a b
        (KS.operator t.val a b h) i hlocal
      ∀ z, ((c • J) ⟨R z, R.mem_range_self z⟩).val = T ((c • A) z) := by
    intro R T A J z
    change c • (J ⟨R z, R.mem_range_self z⟩).val = T (c • A z)
    rw [map_smul]
    exact congrArg (fun w ↦ c • w)
      (congrArg Subtype.val (hRestrictionOperatorEvaluation i a b h hlocal z))
  have hLocalLowestNormalizedEvaluation {l : Type} [LieRing l] [LieAlgebra ℂ l]
      (i : l →ₗ⁅ℂ⁆ g) (a b : QuaternionicOrdinaryChamber s) (h : KS.regular t.val a b)
      (hlocal : (quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a i).ker ≤
        ((quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val b i).comp
          (GKModule.linearMap (KS.operator t.val a b h))).ker) (c : ℂ)
      (hnormalized :
        letI := δ.action
        letI := (chamberFamily t.val a).coaction
        letI := (chamberFamily t.val b).coaction
        let A := GKModule.toComoduleHom (GKModule.morphism_intertwines (KS.operator t.val a b h))
        ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V) v,
          compactChamberFrobeniusMap δ b ((c⁻¹ • A).comp f) v =
            compactChamberFrobeniusMap δ a f v) :
      letI := δ.action
      letI := (chamberFamily t.val a).coaction
      letI := (chamberFamily t.val b).coaction
      let R := quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a i
      let J := quaternionicChamberRestrictionOperator s m lam F.exponentsAt t.val a b
        (KS.operator t.val a b h) i hlocal
      ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V) v,
        let z := f ((pointRepresentation δ.action) (chamberCompactReordering b) v)
        ((c⁻¹ • J) ⟨R z, R.mem_range_self z⟩).val 1 = compactChamberFrobeniusMap δ a f v := by
    letI := δ.action
    letI := (chamberFamily t.val a).coaction
    letI := (chamberFamily t.val b).coaction
    intro R J f v z
    let T := quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val b i
    let A := GKModule.linearMap (KS.operator t.val a b h)
    calc
      ((c⁻¹ • J) ⟨R z, R.mem_range_self z⟩).val 1 = T ((c⁻¹ • A) z) 1 :=
        congrArg (fun w : UniversalEnvelopingAlgebra ℂ l →ₗ[ℂ]
          (⨂[ℂ] j : Fin s, Sym[ℂ]^(lam j) (ℂ × ℂ)) ↦ w 1)
            (hRestrictionOperatorScaledEvaluation i a b h hlocal c⁻¹ z)
      _ = quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) b ((c⁻¹ • A) z) :=
        hCoefficientOne i b ((c⁻¹ • A) z)
      _ = compactChamberFrobeniusMap δ a f v := by
        change compactChamberFrobeniusMap δ b
          ((c⁻¹ • GKModule.toComoduleHom
            (GKModule.morphism_intertwines (KS.operator t.val a b h))).comp f) v = _
        exact hnormalized f v
  let endCompactProductInclusion :=
    (quaternionicCompactOriginalTangentInclusion (1 + m) 1).comp
      (quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm.toLieHom
  let endPositiveCompactInclusion := endCompactProductInclusion.comp
    (LieHom.inl ℂ (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
      (LieAlgebra.Symplectic.sp (Fin 1) ℂ))
  let endLinePositive :=
    (symplecticCoordinateLieEquiv
      (finSumFinEquiv : Fin 1 ⊕ Fin m ≃ Fin (1 + m))).toLieHom.comp
        ((quaternionicCompactBlockLieHom (Fin 1) (Fin m)).comp
          (LieHom.inl ℂ (LieAlgebra.Symplectic.sp (Fin 1) ℂ)
            (LieAlgebra.Symplectic.sp (Fin m) ℂ)))
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
  have hEndCompactSplitCoordinates
      (X Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) :
      quaternionicOrdinarySplitMatrixCoordinates 1 m ℂ
        ((quaternionicSymplecticComplexification
          (signaturePlaneSign (Fin (1 + m)) (Fin 1))
          (signaturePlaneSign_square _ _))
            (endCompactProductInclusion (endLinePositive X, Y))).val =
        Matrix.fromBlocks (Matrix.fromBlocks X.val 0 0
          (0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)) 0 0 Y.val := by
    let C := quaternionicSymplecticComplexification
      (signaturePlaneSign (Fin (1 + m)) (Fin 1)) (signaturePlaneSign_square _ _)
    change quaternionicOrdinarySplitMatrixCoordinates 1 m ℂ
      (C (C.symm (quaternionicCompactBlockLieHom (Fin (1 + m)) (Fin 1)
        ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1)
          ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm
            (endLinePositive X, Y)))))).val = _
    rw [C.apply_symm_apply, LieEquiv.apply_symm_apply]
    have hline : (endLinePositive X).val = symplecticCoordinateReindex
        (finSumFinEquiv : Fin 1 ⊕ Fin m ≃ Fin (1 + m))
          ((quaternionicCompactBlockCoordinates (Fin 1) (Fin m)).symm
            (Matrix.fromBlocks X.val 0 0
              (0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ))) := rfl
    change quaternionicOrdinarySplitMatrixCoordinates 1 m ℂ
      ((quaternionicCompactBlockCoordinates (Fin (1 + m)) (Fin 1)).symm
        (Matrix.fromBlocks (endLinePositive X).val 0 0 Y.val)) = _
    rw [hline]
    ext (((i | i) | (z | z)) | (i | i)) (((j | j) | (w | w)) | (j | j)) <;>
      simp [quaternionicOrdinarySplitMatrixCoordinates, quaternionicOrdinarySplitIndices,
        quaternionicCompactBlockCoordinates, symplecticCoordinateReindex,
        Matrix.reindexAlgEquiv, Matrix.reindex_apply, Matrix.symm_reindexAlgEquiv,
        Matrix.fromBlocks]
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
  have hEndPairedCompactParabolic (X : LieAlgebra.Symplectic.sp (Fin 1) ℂ) :
      endCompactProductInclusion (endLinePositive X, exchangeSignLieEquiv (Fin 1) X) ∈
        quaternionicResidualOrdinaryParabolic 1 m (quaternionicResidualRegularParameters 1) := by
    let C := quaternionicSymplecticComplexification
      (signaturePlaneSign (Fin (1 + m)) (Fin 1)) (signaturePlaneSign_square _ _)
    let H := (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 1 m
      (quaternionicResidualRegularParameters 1)
    have hH : (C H).val = (quaternionicResidualSplitElement 1 m
        (quaternionicResidualRegularParameters 1)).val.val := by
      change (quaternionicSymplecticComplexificationMap _ H).val = _
      rw [quaternionicSymplecticComplexificationMap_tmul, one_smul]
    have hW : symplecticLineWeightMatrix
        (fun i : Fin 1 ↦ ((quaternionicResidualRegularParameters 1 i : ℝ) : ℂ)) = 1 := by
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        norm_num [symplecticLineWeightMatrix, quaternionicResidualRegularParameters, Matrix.diagonal_apply, Matrix.one_apply]
    have hc := pairedCompactBlock_commutes_split X.val
      (0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)
      (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ)
      (symplecticSignMatrix (Fin 1) ℂ) (symplecticSignMatrix_square (Fin 1) ℂ)
      (Commute.one_right X.val)
    have hz : ⁅H, endCompactProductInclusion
        (endLinePositive X, exchangeSignLieEquiv (Fin 1) X)⁆ = 0 := by
      apply C.injective
      rw [C.toLieHom.map_lie, map_zero]
      apply Subtype.ext
      apply (quaternionicOrdinarySplitMatrixCoordinates 1 m ℂ).injective
      change quaternionicOrdinarySplitMatrixCoordinates 1 m ℂ
        ((C H).val * (C (endCompactProductInclusion
          (endLinePositive X, exchangeSignLieEquiv (Fin 1) X))).val -
          (C (endCompactProductInclusion
            (endLinePositive X, exchangeSignLieEquiv (Fin 1) X))).val * (C H).val) = 0
      rw [map_sub, map_mul, map_mul, hH,
        quaternionicResidualSplitElement_paired_blocks, hW, hEndCompactSplitCoordinates,
        exchangeSignLieEquiv_val]
      exact sub_eq_zero.mpr hc.eq.symm
    apply Submodule.mem_iSup_of_mem (⟨0, le_rfl⟩ : {r : ℝ // 0 ≤ r})
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅H, endCompactProductInclusion
      (endLinePositive X, exchangeSignLieEquiv (Fin 1) X)⁆ = ((0 : ℝ) : ℂ) • _
    rw [hz, Complex.ofReal_zero, zero_smul]
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
  have hEndPositiveCompactSpan :
      (quaternionicResidualOrdinaryParabolic 1 m
        (quaternionicResidualRegularParameters 1)).toSubmodule ⊔
          endPositiveCompactInclusion.range.toSubmodule = ⊤ := by
    let P₁ := originalQuaternionicSymplecticCartanPair (1 + m) 1
    apply top_unique
    rw [← quaternionicResidualOrdinaryParabolic_compact_sum 1 m
      (quaternionicResidualRegularParameters 1)]
    refine sup_le le_sup_left ?_
    intro z hz
    change z ∈ P₁.k at hz
    rw [← show P₁.inclusion.range = P₁.k from P₁.range_eq_fixed] at hz
    obtain ⟨D, rfl⟩ := hz
    let XY := quaternionicCompactProductDefiningLieEquiv (1 + m) 1 D
    let X := (exchangeSignLieEquiv (Fin 1)).symm XY.2
    have hD : P₁.inclusion D = endCompactProductInclusion (XY.1, XY.2) := by
      change quaternionicCompactOriginalTangentInclusion (1 + m) 1 D =
        quaternionicCompactOriginalTangentInclusion (1 + m) 1
          ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm
            ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1) D))
      rw [LieEquiv.symm_apply_apply]
    have he : endCompactProductInclusion (XY.1, XY.2) =
        endCompactProductInclusion (endLinePositive X, exchangeSignLieEquiv (Fin 1) X) +
          endPositiveCompactInclusion (XY.1 - endLinePositive X) := by
      have hp : (XY.1, XY.2) =
          (endLinePositive X, exchangeSignLieEquiv (Fin 1) X) +
            (XY.1 - endLinePositive X, (0 : LieAlgebra.Symplectic.sp (Fin 1) ℂ)) := by
        rw [Prod.mk_add_mk, add_zero, add_comm (endLinePositive X), sub_add_cancel]
        exact congrArg (fun Y ↦ (XY.1, Y)) ((exchangeSignLieEquiv (Fin 1)).apply_symm_apply XY.2).symm
      exact (congrArg endCompactProductInclusion hp).trans (map_add endCompactProductInclusion _ _)
    exact Submodule.mem_sup.mpr
      ⟨_, hEndPairedCompactParabolic X, _, ⟨XY.1 - endLinePositive X, rfl⟩,
        (hD.trans he).symm⟩
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
  have hEndLowestPositiveDifferential
      (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ) (v : Fin δ.dim → ℂ) :
      letI := δ.action
      TauCeti.Comodule.coactComponent
        (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1)) (quaternionicFirstEndCompactTangent n m
          ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm (X, 0)))) v = 0 := by
    have hd := hLowestPositiveDifferential
    dsimp only [globalCoordinates, s] at hd
    let Z := quaternionicFirstEndCompactTangent n m
      ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm (X, 0))
    have hz : ((quaternionicCompactProductDefiningLieEquiv (n + 1 + m) (n + 1)) Z).2 = 0 :=
      (congrArg Prod.snd (hFirstEndCompactPair X 0)).trans
        (quaternionicFirstEndNegativeCompactHom n).map_zero
    exact hd Z hz v
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
  have hEndLowestPositiveAction (a : QuaternionicOrdinaryChamber s) :
      letI := δ.action
      letI := (chamberFamily t.val a).coaction
      ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V)
        (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ) (v : Fin δ.dim → ℂ),
        (chamberFamily t.val a).action
          (quaternionicFirstEndInclusion s m hs (endPositiveCompactInclusion X)) (f v) = 0 := by
    letI := δ.action
    letI := (chamberFamily t.val a).coaction
    intro f X v
    have he := quaternionicFirstEndCompactMap_intertwines n m (chamberFamily t.val a) f
      ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm (X, 0)) v
    change (chamberFamily t.val a).action
        (quaternionicFirstEndInclusion s m hs (endPositiveCompactInclusion X)) (f v) =
      f (TauCeti.Comodule.coactComponent
        (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1)) (quaternionicFirstEndCompactTangent n m
          ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm (X, 0)))) v) at he
    rw [hEndLowestPositiveDifferential, map_zero] at he
    exact he
  have hEndCoefficientCoinduction (a : QuaternionicOrdinaryChamber s)
      (z : (chamberFamily t.val a).V)
      (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie
        (signaturePlaneSign (Fin (1 + m)) (Fin 1)))) :
      quaternionicChamberFibreCoordinates s m lam a
        ((quaternionicFirstEndToCoinduction n m (quaternionicChamberDegrees a lam)
          (quaternionicChamberExponents a (F.exponentsAt t.val)) z) u) =
        quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a
          (quaternionicFirstEndInclusion s m hs) z u := rfl
  have hEndChamberSplitEvaluation (a : QuaternionicOrdinaryChamber s)
      (z : (chamberFamily t.val a).V) :
      quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a
          ((chamberFamily t.val a).action (quaternionicFirstEndInclusion s m hs
            (quaternionicResidualOrdinarySplitParabolicElement 1 m ![1]).val) z) =
        (2 * (quaternionicChamberExponents a (F.exponentsAt t.val) 0 : ℂ) +
          2 * (m : ℂ) + 3) •
          quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a z := by
    have h := quaternionicFirstEndEvaluation_parabolic n m (quaternionicChamberDegrees a lam)
      (quaternionicChamberExponents a (F.exponentsAt t.val))
      (quaternionicResidualOrdinarySplitParabolicElement 1 m ![1]) z
    have hsplit := h.trans (quaternionicFirstEndNormalizedInducingAction_split n m
      (quaternionicChamberDegrees a lam) (quaternionicChamberExponents a (F.exponentsAt t.val)) _)
    let E := quaternionicChamberFibreCoordinates s m lam a
    exact (congrArg E hsplit).trans (map_smul E _ _)
  let endNoncompactTensor :
      ((Fin (1 + m) ⊕ Fin (1 + m) → ℂ) ⊗[ℂ] (Fin 1 ⊕ Fin 1 → ℂ)) →ₗ[ℂ]
        (ℂ ⊗[ℝ] quaternionicSymplecticRealLie
          (signaturePlaneSign (Fin (1 + m)) (Fin 1))) :=
    (quaternionicSymplecticComplexification
      (signaturePlaneSign (Fin (1 + m)) (Fin 1)) (signaturePlaneSign_square _ _)).symm.toLinearMap.comp
      ((quaternionicNoncompactSpace (I := Fin (1 + m)) (J := Fin 1)).subtype.comp
        (quaternionicNoncompactTensorEquiv (I := Fin (1 + m)) (J := Fin 1)).toLinearMap)
  let endNoncompactSlice (w : Fin 1 ⊕ Fin 1 → ℂ) :=
    endNoncompactTensor.comp
      ((TensorProduct.mk ℂ (Fin (1 + m) ⊕ Fin (1 + m) → ℂ)
        (Fin 1 ⊕ Fin 1 → ℂ)).flip w)
  have hEndNoncompactBracket
      (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
      (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ)
      (v : Fin (1 + m) ⊕ Fin (1 + m) → ℂ) (w : Fin 1 ⊕ Fin 1 → ℂ) :
      ⁅endCompactProductInclusion (X, Y), endNoncompactSlice w v⁆ =
        endNoncompactSlice w (minusculeDefiningLieHom X v) +
          endNoncompactSlice (minusculeDefiningLieHom Y w) v := by
    let Z := (quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm (X, Y)
    have h := originalQuaternionic_noncompact_tensor_lie (1 + m) 1 Z v w
    dsimp only [Z] at h
    simp only [LieEquiv.apply_symm_apply] at h
    change ⁅endCompactProductInclusion (X, Y), endNoncompactTensor (v ⊗ₜ[ℂ] w)⁆ =
      endNoncompactTensor (X.val.mulVec v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] Y.val.mulVec w) at h
    rw [map_add] at h
    exact h
  have hEndNoncompactPositiveBracket
      (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
      (v : Fin (1 + m) ⊕ Fin (1 + m) → ℂ) (w : Fin 1 ⊕ Fin 1 → ℂ) :
      ⁅endPositiveCompactInclusion X, endNoncompactSlice w v⁆ =
        endNoncompactSlice w (minusculeDefiningLieHom X v) := by
    have h := hEndNoncompactBracket X 0 v w
    change ⁅endPositiveCompactInclusion X, endNoncompactSlice w v⁆ =
      endNoncompactSlice w (minusculeDefiningLieHom X v) +
        endNoncompactTensor (v ⊗ₜ[ℂ] minusculeDefiningLieHom 0 w) at h
    simpa only [map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero] using h
  let endPositiveIndex := Fin (1 + m) ⊕ Fin (1 + m)
  let endPositiveDefining := endPositiveIndex → ℂ
  let endPositiveE (k : Fin (1 + m)) : endPositiveDefining := Pi.single (.inl k) 1
  let endPositiveF (k : Fin (1 + m)) : endPositiveDefining := Pi.single (.inr k) 1
  let endNegativeE : Fin 1 ⊕ Fin 1 → ℂ := Pi.single (.inl 0) 1
  let endNegativeF : Fin 1 ⊕ Fin 1 → ℂ := Pi.single (.inr 0) 1
  let endSplit := (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 1 m ![1]
  let endComplexification := quaternionicSymplecticComplexification
    (signaturePlaneSign (Fin (1 + m)) (Fin 1)) (signaturePlaneSign_square _ _)
  let endBlockCoordinates := quaternionicCompactBlockCoordinates (Fin (1 + m)) (Fin 1)
  let endBlockMatrix := endBlockCoordinates.toLinearMap.comp
    ((LieAlgebra.Symplectic.sp (Fin (1 + m) ⊕ Fin 1) ℂ).incl.toLinearMap.comp
      endComplexification.toLinearMap)
  have hEndBlockMatrix_injective : Function.Injective endBlockMatrix :=
    endBlockCoordinates.injective.comp (Subtype.val_injective.comp endComplexification.injective)
  have hEndBlockMatrix_lie (X Y : ℂ ⊗[ℝ] quaternionicSymplecticRealLie
      (signaturePlaneSign (Fin (1 + m)) (Fin 1))) :
      endBlockMatrix ⁅X, Y⁆ = endBlockMatrix X * endBlockMatrix Y - endBlockMatrix Y * endBlockMatrix X := by
    change endBlockCoordinates (endComplexification ⁅X, Y⁆).val = _
    rw [endComplexification.map_lie]
    change endBlockCoordinates ((endComplexification X).val * (endComplexification Y).val -
      (endComplexification Y).val * (endComplexification X).val) = _
    rw [map_sub, map_mul, map_mul] <;> rfl
  have hEndBlockMatrix_compact (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
      (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) :
      endBlockMatrix (endCompactProductInclusion (X, Y)) = Matrix.fromBlocks X.val 0 0 Y.val := by
    let D := (quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm (X, Y)
    have h := quaternionicCompactOriginalTangentInclusion_matrix (1 + m) 1 D
    change endBlockCoordinates (endComplexification
        (quaternionicCompactOriginalTangentInclusion (1 + m) 1 D)).val = _
    rw [h, endBlockCoordinates.apply_symm_apply]
    dsimp only [D]
    rw [LieEquiv.apply_symm_apply]
  have hEndSliceBlockMatrix_basis (i : endPositiveIndex) (j : Fin 1 ⊕ Fin 1) :
      endBlockMatrix (endNoncompactSlice (Pi.single j 1) (Pi.single i 1)) =
        Matrix.fromBlocks 0 (Matrix.single i j (1 : ℂ) * Matrix.J (Fin 1) ℂ)
          (Matrix.single j i (1 : ℂ) * Matrix.J (Fin (1 + m)) ℂ) 0 := by
    let T := quaternionicNoncompactTensorEquiv (I := Fin (1 + m)) (J := Fin 1)
    change endBlockCoordinates
      (endComplexification (endComplexification.symm (T (Pi.single i 1 ⊗ₜ[ℂ] Pi.single j 1)).val)).val = _
    rw [endComplexification.apply_symm_apply, quaternionicNoncompactTensorEquiv_tmul]
    have hsingle : Matrix.vecMulVec (Pi.single i (1 : ℂ)) (Pi.single j 1) = Matrix.single i j 1 := by
      exact (Matrix.single_eq_single_vecMulVec_single i j).symm
    rw [hsingle]
    change endBlockCoordinates (endBlockCoordinates.symm (Matrix.fromBlocks 0
      (Matrix.single i j (1 : ℂ) * Matrix.J (Fin 1) ℂ)
      ((Matrix.single i j (1 : ℂ)).transpose * Matrix.J (Fin (1 + m)) ℂ) 0)) = _
    rw [endBlockCoordinates.apply_symm_apply, Matrix.transpose_single]
  have hEndSingleMulJ {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype J]
      (a : I) (b : J) :
      Matrix.single a (Sum.inl b : J ⊕ J) (1 : ℂ) * Matrix.J J ℂ = -Matrix.single a (Sum.inr b : J ⊕ J) 1 ∧
        Matrix.single a (Sum.inr b : J ⊕ J) (1 : ℂ) * Matrix.J J ℂ = Matrix.single a (Sum.inl b : J ⊕ J) 1 := by
    constructor <;> ext i (j | j) <;> by_cases hi : i = a
    all_goals first
      | subst i; simp [Matrix.single_mul_apply_same, Matrix.J, Matrix.one_apply, Matrix.single_apply, eq_comm]
      | simp [Matrix.single_mul_apply_of_ne _ _ _ _ _ hi, Matrix.single_apply, hi, Ne.symm hi]
  have hEndSliceEE (k : Fin (1 + m)) :
      endBlockMatrix (endNoncompactSlice endNegativeE (endPositiveE k)) =
        Matrix.fromBlocks 0 (-Matrix.single (.inl k) (.inr 0) (1 : ℂ))
          (-Matrix.single (.inl 0) (.inr k) (1 : ℂ)) 0 := by
    rw [show endNegativeE = Pi.single (.inl 0) 1 from rfl,
      show endPositiveE k = Pi.single (.inl k) 1 from rfl, hEndSliceBlockMatrix_basis,
      (hEndSingleMulJ (I := endPositiveIndex) (.inl k) (0 : Fin 1)).1, (hEndSingleMulJ (I := Fin 1 ⊕ Fin 1) (.inl (0 : Fin 1)) k).1]
  have hEndSliceFE (k : Fin (1 + m)) :
      endBlockMatrix (endNoncompactSlice endNegativeE (endPositiveF k)) =
        Matrix.fromBlocks 0 (-Matrix.single (.inr k) (.inr 0) (1 : ℂ))
          (Matrix.single (.inl 0) (.inl k) (1 : ℂ)) 0 := by
    rw [show endNegativeE = Pi.single (.inl 0) 1 from rfl,
      show endPositiveF k = Pi.single (.inr k) 1 from rfl, hEndSliceBlockMatrix_basis,
      (hEndSingleMulJ (I := endPositiveIndex) (.inr k) (0 : Fin 1)).1, (hEndSingleMulJ (I := Fin 1 ⊕ Fin 1) (.inl (0 : Fin 1)) k).2]
  have hEndSliceEF (k : Fin (1 + m)) :
      endBlockMatrix (endNoncompactSlice endNegativeF (endPositiveE k)) =
        Matrix.fromBlocks 0 (Matrix.single (.inl k) (.inl 0) (1 : ℂ))
          (-Matrix.single (.inr 0) (.inr k) (1 : ℂ)) 0 := by
    rw [show endNegativeF = Pi.single (.inr 0) 1 from rfl,
      show endPositiveE k = Pi.single (.inl k) 1 from rfl, hEndSliceBlockMatrix_basis,
      (hEndSingleMulJ (I := endPositiveIndex) (.inl k) (0 : Fin 1)).2, (hEndSingleMulJ (I := Fin 1 ⊕ Fin 1) (.inr (0 : Fin 1)) k).1]
  have hEndSplitBasis : endSplit =
      endNoncompactSlice endNegativeF (endPositiveE 0) +
        endNoncompactSlice endNegativeE (endPositiveF 0) := by
    apply hEndBlockMatrix_injective
    rw [map_add, hEndSliceEF, hEndSliceFE, Matrix.fromBlocks_add]
    have hsplit : (endComplexification endSplit).val =
        (quaternionicResidualSplitElement 1 m ![1]).val.val := by
      change (quaternionicSymplecticComplexificationMap _ ((1 : ℂ) ⊗ₜ[ℝ]
        quaternionicResidualSplitElement 1 m ![1])).val = _
      rw [quaternionicSymplecticComplexificationMap_tmul, one_smul]
    change endBlockCoordinates (endComplexification endSplit).val = _
    rw [hsplit]
    ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
      simp [endBlockCoordinates, quaternionicCompactBlockCoordinates,
        quaternionicResidualSplitElement, quaternionicCrossSplitElement_matrix,
        quaternionicResidualSplitBlock, SectionFour.symplecticLeviMatrix,
        Matrix.reindexAlgEquiv, Matrix.reindex_apply, Matrix.fromBlocks, Matrix.single_apply,
        Matrix.one_apply, Matrix.conjTranspose_apply, Fin.eq_zero, show Fin.castAdd m (0 : Fin 1) = 0 from Fin.ext rfl, eq_comm]
  let endUpperBracket (k : Fin (1 + m)) := -SectionFour.symplecticUpper (SectionFour.symmetricRoot 0 k)
  let endDiagonalBracket (k : Fin (1 + m)) := minusculeDifferenceRoot 0 k
  let endNegativeH := (minusculeDiagonal (Pi.single (0 : Fin 1) (1 : ℂ))).val
  have hEndSplitBracketE (k : Fin (1 + m)) :
      ⁅endSplit, endNoncompactSlice endNegativeE (endPositiveE k)⁆ =
        endCompactProductInclusion (endUpperBracket k,
          if k = 0 then -minusculeLongRoot (0 : Fin 1) else 0) := by
    apply hEndBlockMatrix_injective
    rw [hEndBlockMatrix_lie, hEndBlockMatrix_compact]
    simp only [hEndSplitBasis, map_add, hEndSliceEF, hEndSliceFE, hEndSliceEE, Matrix.fromBlocks_add]
    by_cases hk : k = 0
    · subst k
      simp only [if_pos rfl, zero_add, Matrix.fromBlocks_multiply,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_neg, Matrix.neg_mul, Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne, Sum.inl_ne_inr, Sum.inr_ne_inl, mul_one, neg_zero,
        sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
      ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
        simp [endUpperBracket, minusculeLongRoot, SectionFour.symplecticUpper, SectionFour.symmetricRoot,
          Matrix.fromBlocks, Matrix.single_apply, eq_comm] <;> ring
    · simp (disch := simp [hk, Ne.symm hk]) only [if_neg hk, zero_add, Matrix.fromBlocks_multiply,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_neg, Matrix.neg_mul, Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne, Sum.inl_ne_inr, Sum.inr_ne_inl, Sum.inl.injEq,
        Sum.inr.injEq, hk, Ne.symm hk, mul_one, neg_zero, sub_eq_add_neg,
        Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
      ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
        simp [endUpperBracket, SectionFour.symplecticUpper, SectionFour.symmetricRoot,
          Matrix.fromBlocks, Matrix.single_apply, eq_comm] <;> ring
  have hEndSplitBracketF (k : Fin (1 + m)) :
      ⁅endSplit, endNoncompactSlice endNegativeE (endPositiveF k)⁆ =
        endCompactProductInclusion (endDiagonalBracket k, if k = 0 then -endNegativeH else 0) := by
    apply hEndBlockMatrix_injective
    rw [hEndBlockMatrix_lie, hEndBlockMatrix_compact]
    simp only [hEndSplitBasis, map_add, hEndSliceEF, hEndSliceFE, Matrix.fromBlocks_add]
    by_cases hk : k = 0
    · subst k
      simp only [if_pos rfl, zero_add, Matrix.fromBlocks_multiply,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_neg, Matrix.neg_mul, Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne, Sum.inl_ne_inr, Sum.inr_ne_inl, mul_one, neg_zero,
        sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
      ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
        simp [endDiagonalBracket, endNegativeH, minusculeDifferenceRoot, minusculeDiagonal,
          SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix, Matrix.fromBlocks,
          Matrix.single_apply, Matrix.diagonal_apply, Pi.single_apply, eq_comm, Fin.eq_zero] <;> ring
    · simp (disch := simp [hk, Ne.symm hk]) only [if_neg hk, zero_add, Matrix.fromBlocks_multiply,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_neg, Matrix.neg_mul, Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne, Sum.inl_ne_inr, Sum.inr_ne_inl, Sum.inl.injEq,
        Sum.inr.injEq, hk, Ne.symm hk, mul_one, neg_zero, sub_eq_add_neg,
        Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
      ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
        simp [endDiagonalBracket, minusculeDifferenceRoot, SectionFour.symplecticLevi,
          SectionFour.symplecticLeviMatrix, Matrix.fromBlocks, Matrix.single_apply, eq_comm] <;> ring
  have hEndUpperE (k : Fin (1 + m)) :
      minusculeDefiningLieHom (endUpperBracket k) (endPositiveE 0) = 0 := by
    change (endUpperBracket k).val.mulVec (Pi.single (Sum.inl 0) 1) = 0
    rw [Matrix.mulVec_single_one]
    ext (j | j) <;> simp [endPositiveDefining, endPositiveIndex, Pi.neg_apply, Pi.add_apply, Pi.zero_apply, endUpperBracket, SectionFour.symplecticUpper, Matrix.fromBlocks]
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
  have hEndUpperF (k : Fin (1 + m)) :
      minusculeDefiningLieHom (endUpperBracket k) (endPositiveF 0) =
        -(endPositiveE k + if k = 0 then endPositiveE 0 else 0) := by
    change (endUpperBracket k).val.mulVec (Pi.single (Sum.inr 0) 1) = _
    rw [Matrix.mulVec_single_one]
    by_cases hk : k = 0
    · subst k
      ext (j | j) <;> simp [endPositiveDefining, endPositiveIndex, Pi.neg_apply, Pi.add_apply, Pi.zero_apply, endUpperBracket, endPositiveE, SectionFour.symplecticUpper,
        SectionFour.symmetricRoot, Matrix.fromBlocks, Matrix.single_apply, Pi.single_apply, eq_comm]
    · ext (j | j) <;> simp [endPositiveDefining, endPositiveIndex, Pi.neg_apply, Pi.add_apply, Pi.zero_apply, hk, endUpperBracket, endPositiveE, SectionFour.symplecticUpper,
        SectionFour.symmetricRoot, Matrix.fromBlocks, Matrix.single_apply, Pi.single_apply, eq_comm]
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
  have hEndUpperFk (k : Fin (1 + m)) :
      minusculeDefiningLieHom (endUpperBracket k) (endPositiveF k) =
        -(endPositiveE 0 + if k = 0 then endPositiveE 0 else 0) := by
    change (endUpperBracket k).val.mulVec (Pi.single (Sum.inr k) 1) = _
    rw [Matrix.mulVec_single_one]
    by_cases hk : k = 0
    · subst k
      have h := hEndUpperF 0
      change (endUpperBracket 0).val.mulVec (Pi.single (Sum.inr 0) 1) = _ at h
      rw [Matrix.mulVec_single_one] at h
      exact h
    · ext (j | j) <;> simp [endPositiveDefining, endPositiveIndex, Pi.neg_apply, Pi.add_apply, Pi.zero_apply, hk, endUpperBracket, endPositiveE, SectionFour.symplecticUpper,
        SectionFour.symmetricRoot, Matrix.fromBlocks, Matrix.single_apply, Pi.single_apply, eq_comm]
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
  have hEndDiagonalE (k : Fin (1 + m)) :
      minusculeDefiningLieHom (endDiagonalBracket k) (endPositiveE 0) =
        if k = 0 then endPositiveE 0 else 0 := by
    change (endDiagonalBracket k).val.mulVec (Pi.single (Sum.inl 0) 1) = _
    rw [Matrix.mulVec_single_one]
    by_cases hk : k = 0
    · subst k
      ext (j | j) <;> simp [endPositiveDefining, endPositiveIndex, Pi.neg_apply, Pi.add_apply, Pi.zero_apply, endDiagonalBracket, endPositiveE, minusculeDifferenceRoot,
        SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix, Matrix.fromBlocks,
        Matrix.single_apply, Pi.single_apply, eq_comm]
    · ext (j | j) <;> simp [endPositiveDefining, endPositiveIndex, Pi.neg_apply, Pi.add_apply, Pi.zero_apply, hk, endDiagonalBracket, minusculeDifferenceRoot,
        SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix, Matrix.fromBlocks,
        Matrix.single_apply, eq_comm]
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
  have hEndDiagonalF (k : Fin (1 + m)) :
      minusculeDefiningLieHom (endDiagonalBracket k) (endPositiveF 0) = -endPositiveF k := by
    change (endDiagonalBracket k).val.mulVec (Pi.single (Sum.inr 0) 1) = _
    rw [Matrix.mulVec_single_one]
    ext (j | j) <;> simp [endPositiveDefining, endPositiveIndex, Pi.neg_apply, Pi.add_apply, Pi.zero_apply, endDiagonalBracket, endPositiveF, minusculeDifferenceRoot,
      SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix, Matrix.fromBlocks,
      Matrix.single_apply, Pi.single_apply, eq_comm]
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
  have hEndDiagonalEk (k : Fin (1 + m)) :
      minusculeDefiningLieHom (endDiagonalBracket k) (endPositiveE k) = endPositiveE 0 := by
    change (endDiagonalBracket k).val.mulVec (Pi.single (Sum.inl k) 1) = _
    rw [Matrix.mulVec_single_one]
    ext (j | j) <;> simp [endPositiveDefining, endPositiveIndex, Pi.neg_apply, Pi.add_apply, Pi.zero_apply, endDiagonalBracket, endPositiveE, minusculeDifferenceRoot,
      SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix, Matrix.fromBlocks,
      Matrix.single_apply, Pi.single_apply, eq_comm]
  have hEndNegativeLongE :
      minusculeDefiningLieHom (-minusculeLongRoot 0) endNegativeE = 0 := by
    change (-minusculeLongRoot 0 : LieAlgebra.Symplectic.sp (Fin 1) ℂ).val.mulVec
      (Pi.single (Sum.inl 0) 1) = 0
    rw [Matrix.mulVec_single_one]
    ext (j | j) <;> simp [minusculeLongRoot, SectionFour.symplecticUpper, Matrix.fromBlocks]
  have hEndNegativeLongF :
      minusculeDefiningLieHom (-minusculeLongRoot 0) endNegativeF = (-2 : ℂ) • endNegativeE := by
    change (-minusculeLongRoot 0 : LieAlgebra.Symplectic.sp (Fin 1) ℂ).val.mulVec
      (Pi.single (Sum.inr 0) 1) = _
    rw [Matrix.mulVec_single_one]
    ext (j | j) <;> fin_cases j <;> norm_num [endNegativeE, minusculeLongRoot,
      SectionFour.symplecticUpper, SectionFour.symmetricRoot, Matrix.fromBlocks, Matrix.single_apply, Pi.single_apply] <;> decide
  have hEndNegativeHE :
      minusculeDefiningLieHom (-endNegativeH) endNegativeE = -endNegativeE := by
    change (-endNegativeH).val.mulVec (Pi.single (Sum.inl 0) 1) = _
    rw [Matrix.mulVec_single_one]
    ext (j | j) <;> fin_cases j <;> simp [endNegativeH, endNegativeE, minusculeDiagonal,
      SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix, Matrix.fromBlocks,
      Matrix.diagonal_apply, Pi.single_apply]
  have hEndNegativeHF :
      minusculeDefiningLieHom (-endNegativeH) endNegativeF = endNegativeF := by
    change (-endNegativeH).val.mulVec (Pi.single (Sum.inr 0) 1) = _
    rw [Matrix.mulVec_single_one]
    ext (j | j) <;> fin_cases j <;> simp [endNegativeH, endNegativeF, minusculeDiagonal,
      SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix, Matrix.fromBlocks,
      Matrix.diagonal_apply, Pi.single_apply]
  have hEndSlice_smul_left (c : ℂ) (v : endPositiveDefining) (w : Fin 1 ⊕ Fin 1 → ℂ) :
      endNoncompactSlice (c • w) v = c • endNoncompactSlice w v := by
    change endNoncompactTensor (v ⊗ₜ[ℂ] (c • w)) = _
    rw [TensorProduct.tmul_smul, map_smul] <;> rfl
  have hEndSlice_zero_left (v : endPositiveDefining) :
      endNoncompactSlice 0 v = 0 := by
    change endNoncompactTensor (v ⊗ₜ[ℂ] 0) = 0
    rw [TensorProduct.tmul_zero, map_zero]
  have hEndBracketCompactSplit (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
      (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) :
      ⁅endSplit, endCompactProductInclusion (X, Y)⁆ =
        -(endNoncompactSlice endNegativeF (minusculeDefiningLieHom X (endPositiveE 0)) +
          endNoncompactSlice (minusculeDefiningLieHom Y endNegativeF) (endPositiveE 0) +
          (endNoncompactSlice endNegativeE (minusculeDefiningLieHom X (endPositiveF 0)) +
            endNoncompactSlice (minusculeDefiningLieHom Y endNegativeE) (endPositiveF 0))) := by
    rw [← lie_skew, hEndSplitBasis, lie_add, hEndNoncompactBracket, hEndNoncompactBracket]
  have hEndSplitSquareEResidual (k : Fin (1 + m)) (hk : k ≠ 0) :
      ⁅endSplit, ⁅endSplit, endNoncompactSlice endNegativeE (endPositiveE k)⁆⁆ =
        endNoncompactSlice endNegativeE (endPositiveE k) := by
    rw [hEndSplitBracketE, if_neg hk, hEndBracketCompactSplit, hEndUpperE, hEndUpperF, if_neg hk]
    simp only [map_zero, LinearMap.zero_apply, hEndSlice_zero_left, add_zero, zero_add, map_neg, neg_neg]
  have hEndSplitSquareFResidual (k : Fin (1 + m)) (hk : k ≠ 0) :
      ⁅endSplit, ⁅endSplit, endNoncompactSlice endNegativeE (endPositiveF k)⁆⁆ =
        endNoncompactSlice endNegativeE (endPositiveF k) := by
    rw [hEndSplitBracketF, if_neg hk, hEndBracketCompactSplit, hEndDiagonalE, if_neg hk, hEndDiagonalF]
    simp only [map_zero, LinearMap.zero_apply, hEndSlice_zero_left, add_zero, zero_add, map_neg, neg_neg]
  have hEndSplitSquareEFirst :
      ⁅endSplit, ⁅endSplit, endNoncompactSlice endNegativeE (endPositiveE 0)⁆⁆ =
        (2 : ℂ) ^ 2 • endNoncompactSlice endNegativeE (endPositiveE 0) := by
    rw [hEndSplitBracketE, if_pos rfl, hEndBracketCompactSplit, hEndUpperE, hEndUpperF,
      if_pos rfl, hEndNegativeLongE, hEndNegativeLongF]
    simp only [map_zero, hEndSlice_zero_left, map_neg, map_add, hEndSlice_smul_left, add_zero, zero_add]
    module
  let endFirstFTraceFree := endNoncompactSlice endNegativeE (endPositiveF 0) - (1 / 2 : ℂ) • endSplit
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
  have hEndFirstFTraceFreeBracket : ⁅endSplit, endFirstFTraceFree⁆ =
      endCompactProductInclusion (endDiagonalBracket 0, -endNegativeH) := by
    dsimp only [endFirstFTraceFree]
    have hsub {V : Type} [LieRing V] [LieAlgebra ℂ V] (A B : V) :
        ⁅A, B - (1 / 2 : ℂ) • A⁆ = ⁅A, B⁆ := by
      rw [lie_sub, LieAlgebra.lie_smul, lie_self, smul_zero, sub_zero]
    exact (hsub endSplit (endNoncompactSlice endNegativeE (endPositiveF 0))).trans
      ((hEndSplitBracketF 0).trans (congrArg
        (fun Y ↦ endCompactProductInclusion (endDiagonalBracket 0, Y))
        (if_pos (rfl : (0 : Fin (1 + m)) = 0))))
  have hEndSplitSquareFFirst :
      ⁅endSplit, ⁅endSplit, endFirstFTraceFree⁆⁆ = (2 : ℂ) ^ 2 • endFirstFTraceFree := by
    rw [hEndFirstFTraceFreeBracket, hEndBracketCompactSplit, hEndDiagonalE, if_pos rfl,
      hEndDiagonalF, hEndNegativeHE, hEndNegativeHF]
    have hneg (v : endPositiveDefining) : endNoncompactSlice (-endNegativeE) v =
        -endNoncompactSlice endNegativeE v := by
      simpa only [neg_one_smul] using hEndSlice_smul_left (-1) v endNegativeE
    simp only [endFirstFTraceFree, hEndSplitBasis, hneg, map_neg]
    module
  have hEndChamberSpectralEvaluation (a : QuaternionicOrdinaryChamber s)
      (r : ℝ) (hr : 0 < r) (Y : ℂ ⊗[ℝ] quaternionicSymplecticRealLie
        (signaturePlaneSign (Fin (1 + m)) (Fin 1)))
      (hY : ⁅endSplit, ⁅endSplit, Y⁆⁆ = (r : ℂ) ^ 2 • Y) (v : (chamberFamily t.val a).V) :
      (r : ℂ) • quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a
        ((chamberFamily t.val a).action (quaternionicFirstEndInclusion s m hs Y) v) +
      quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a
        ((chamberFamily t.val a).action (quaternionicFirstEndInclusion s m hs ⁅endSplit, Y⁆) v) = 0 := by
    have h := quaternionicFirstEndEvaluation_spectral_relation n m (quaternionicChamberDegrees a lam)
      (quaternionicChamberExponents a (F.exponentsAt t.val)) r hr Y hY v
    have transport {V W : Type} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
        (E : V ≃ₗ[ℂ] W) {u w : V} (he : (r : ℂ) • u + w = 0) :
        (r : ℂ) • E u + E w = 0 := by
      rw [← map_smul, ← map_add, he, map_zero]
    exact transport (quaternionicChamberFibreCoordinates s m lam a) h
  let endPositiveTensorMatrix : (endPositiveDefining ⊗[ℂ] endPositiveDefining) ≃ₗ[ℂ]
      Matrix endPositiveIndex endPositiveIndex ℂ :=
    (TensorProduct.piScalarRight ℂ ℂ endPositiveDefining endPositiveIndex).trans
      (Matrix.transposeLinearEquiv endPositiveIndex endPositiveIndex ℂ ℂ)
  have hEndPositiveTensorMatrix_tmul (v u : endPositiveDefining) :
      endPositiveTensorMatrix (v ⊗ₜ[ℂ] u) = Matrix.vecMulVec v u := by
    ext a b
    change u b • v a = v a * u b
    exact mul_comm _ _
  let endPositiveSymplecticTensor := endPositiveTensorMatrix.symm (-Matrix.J (Fin (1 + m)) ℂ)
  let endPositiveBasisTensor (k : Fin (1 + m)) :
      endPositiveDefining ⊗[ℂ] endPositiveDefining :=
    (Pi.single (.inl k) 1 ⊗ₜ[ℂ] Pi.single (.inr k) 1) -
      (Pi.single (.inr k) 1 ⊗ₜ[ℂ] Pi.single (.inl k) 1)
  have hEndPositiveSymplecticTensor_sum :
      endPositiveSymplecticTensor = ∑ k, endPositiveBasisTensor k := by
    classical
    apply endPositiveTensorMatrix.injective
    change endPositiveTensorMatrix (endPositiveTensorMatrix.symm (-Matrix.J (Fin (1 + m)) ℂ)) = _
    rw [LinearEquiv.apply_symm_apply, map_sum]
    simp only [endPositiveBasisTensor, map_sub, hEndPositiveTensorMatrix_tmul]
    ext (i | i) (j | j) <;>
      simp [Matrix.sum_apply, Matrix.J, Matrix.vecMulVec, Matrix.one_apply, Pi.single_apply,
        eq_comm, Finset.sum_neg_distrib]
    all_goals
      rw [Finset.sum_eq_single j]
      · by_cases h : i = j
        · subst i
          simp
        · rw [if_neg h, if_pos rfl]
          exact (if_neg (fun he ↦ h (by cases he; rfl))).symm
      · intro k _ hk
        exact if_neg (fun he ↦ hk (by cases he; rfl))
      · simp
  have hEndPositiveSymplecticTensor_fixed
      (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ) :
      TensorProduct.map (minusculeDefiningLieHom X) LinearMap.id endPositiveSymplecticTensor +
        TensorProduct.map LinearMap.id (minusculeDefiningLieHom X) endPositiveSymplecticTensor = 0 := by
    let J := Matrix.J (Fin (1 + m)) ℂ
    have hM (z : endPositiveDefining ⊗[ℂ] endPositiveDefining) :
        endPositiveTensorMatrix
          (TensorProduct.map (minusculeDefiningLieHom X) LinearMap.id z +
            TensorProduct.map LinearMap.id (minusculeDefiningLieHom X) z) =
          X.val * endPositiveTensorMatrix z + endPositiveTensorMatrix z * X.val.transpose := by
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero, add_zero, Matrix.mul_zero, Matrix.zero_mul]
      | tmul v u =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, map_add, hEndPositiveTensorMatrix_tmul]
        change Matrix.vecMulVec (X.val.mulVec v) u + Matrix.vecMulVec v (X.val.mulVec u) = _
        rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
      | add z t hz ht =>
        simp only [map_add, Matrix.mul_add, Matrix.add_mul] at hz ht ⊢
        rw [add_add_add_comm, hz, ht]
        abel
    have hskew : X.val.transpose * J = J * (-X.val) :=
      (mem_skewAdjointMatricesSubmodule J X.val).mp X.property
    have hneg : -(J * X.val.transpose) = X.val * J := by
      calc
        _ = J * (X.val.transpose * J) * J := by
          calc
            _ = (J * X.val.transpose) * (J * J) := by
              rw [show J * J = -1 from Matrix.J_squared (Fin (1 + m)) ℂ]
              simp
            _ = _ := by noncomm_ring
        _ = J * (J * (-X.val)) * J := by rw [hskew]
        _ = ((J * J) * (-X.val)) * J := by noncomm_ring
        _ = _ := by rw [show J * J = -1 from Matrix.J_squared (Fin (1 + m)) ℂ]; simp
    apply endPositiveTensorMatrix.injective
    rw [hM, map_zero]
    change X.val * (endPositiveTensorMatrix (endPositiveTensorMatrix.symm (-J))) +
      endPositiveTensorMatrix (endPositiveTensorMatrix.symm (-J)) * X.val.transpose = 0
    rw [LinearEquiv.apply_symm_apply, Matrix.mul_neg, Matrix.neg_mul, hneg, neg_add_cancel]
  let endPositiveContraction (a : QuaternionicOrdinaryChamber s)
      (w : Fin 1 ⊕ Fin 1 → ℂ) (f : endPositiveDefining →ₗ[ℂ] (chamberFamily t.val a).V) :
      endPositiveDefining ⊗[ℂ] endPositiveDefining →ₗ[ℂ] (chamberFamily t.val a).V :=
    TensorProduct.lift
      { toFun := fun v ↦ ((chamberFamily t.val a).action
          (quaternionicFirstEndInclusion s m hs (endNoncompactSlice w v))).comp f
        map_add' := fun v u ↦ LinearMap.ext fun z ↦ by
          simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply]
        map_smul' := fun c v ↦ LinearMap.ext fun z ↦ by
          simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hEndPositiveContraction_tmul (a : QuaternionicOrdinaryChamber s)
      (w : Fin 1 ⊕ Fin 1 → ℂ) (f : endPositiveDefining →ₗ[ℂ] (chamberFamily t.val a).V)
      (v u : endPositiveDefining) :
      endPositiveContraction a w f (v ⊗ₜ[ℂ] u) = (chamberFamily t.val a).action
        (quaternionicFirstEndInclusion s m hs (endNoncompactSlice w v)) (f u) :=
    TensorProduct.lift.tmul _ _
  have hExchangeCompactSpan :
      exchangeUpperParabolic.toSubmodule ⊔ exchangeLie.incl.range.toSubmodule = ⊤ := by
    apply top_unique
    intro X _
    let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
    let C := Matrix.reindexAlgEquiv ℂ ℂ (Equiv.sumCongr e e)
    let L := symplecticCoordinateLieEquiv e
    obtain ⟨P, K, hsum, hK, hP, _⟩ :=
      symplectic_upper_compact_decomposition (Fin 1) (Fin 1) (C.symm X)
    have hLower (u v : Fin 1 ⊕ Fin 1) :
        (quaternionicCompactBlockCoordinates (Fin 1) (Fin 1) P) (.inr u) (.inl v) = 0 := by
      rw [hP]
      rfl
    have hParabolic : C P ∈ exchangeUpperParabolic := by
      intro u v huv
      have h := (by decide : ∀ i j : Fin 2, ¬ i ≤ j → i = 1 ∧ j = 0)
        (exchangePlane u) (exchangePlane v) huv
      rcases u with u | u <;> rcases v with v | v
      all_goals
        have hu : u = 1 := h.1
        have hv : v = 0 := h.2
        subst u
        subst v
      · exact hLower (.inl 0) (.inl 0)
      · exact hLower (.inl 0) (.inr 0)
      · exact hLower (.inr 0) (.inl 0)
      · exact hLower (.inr 0) (.inr 0)
    have hCompact : C K ∈ exchangeLie.incl.range.toSubmodule :=
      ⟨L ⟨K, hK⟩, rfl⟩
    have hX : X = C P + C K := by
      simpa only [AlgEquiv.apply_symm_apply, map_add] using congrArg C hsum
    rw [hX]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hParabolic)
      (Submodule.mem_sup_right hCompact)
  have hExchangeCompactCoefficientUnique
      {V : Type} [AddCommGroup V] [Module ℂ V]
      (a : QuaternionicOrdinaryChamber s) (e : Fin 2 ↪ Fin s)
      (hadj : (e 0).val = (e 1).val + 1)
      (ρ : exchangeLie →ₗ⁅ℂ⁆ Module.End ℂ V)
      (f f' : V →ₗ[ℂ] (chamberFamily t.val a).V)
      (hf : ∀ X v, f (ρ X v) = (chamberFamily t.val a).action
        (exchangeAmbientLieHom s m e X.val) (f v))
      (hf' : ∀ X v, f' (ρ X v) = (chamberFamily t.val a).action
        (exchangeAmbientLieHom s m e X.val) (f' v))
      (he : ∀ v, quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a (f v) =
        quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a (f' v)) :
      ∀ v, quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a
          (exchangeAmbientLieHom s m e) (f v) =
        quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a
          (exchangeAmbientLieHom s m e) (f' v) := by
    have horder : Antitone (fun j ↦ quaternionicResidualRegularParameters s (e j)) := by
      apply Fin.antitone_iff_succ_le.mpr
      intro j
      rw [Subsingleton.elim j 0]
      change ((e 1).val : ℝ) + 1 ≤ ((e 0).val : ℝ) + 1
      rw [hadj]
      exact add_le_add (Nat.cast_le.mpr (Nat.le_succ _)) le_rfl
    let q := exchangeUpperParabolic
    let x := quaternionicChamberExponents a (F.exponentsAt t.val)
    let «μ» := quaternionicChamberDegrees a lam
    let d := exchangeAmbientNormalizedInducingAction s m e horder «μ» x
    let J := exchangeAmbientToLocalCoinduction s m e horder «μ» x
    intro v
    have hJv := coinduced_intertwiner_eq_of_counit q exchangeLie.incl hExchangeCompactSpan ρ d
      (J.comp f) (J.comp f')
      (fun X w ↦ (congrArg J (hf X w)).trans
        (exchangeAmbientToLocalCoinduction_action s m e horder «μ» x X.val (f w)))
      (fun X w ↦ (congrArg J (hf' X w)).trans
        (exchangeAmbientToLocalCoinduction_action s m e horder «μ» x X.val (f' w)))
      (fun w ↦ (exchangeAmbientToLocalCoinduction_evaluation s m e horder «μ» x (f w)).trans
        (((quaternionicChamberFibreCoordinates s m lam a).injective (he w)).trans
          (exchangeAmbientToLocalCoinduction_evaluation s m e horder «μ» x (f' w)).symm)) v
    ext u
    exact congrArg (fun w ↦ quaternionicChamberFibreCoordinates s m lam a (w u)) hJv
  have hEndPositiveCompactCoefficientUnique
      {V : Type} [AddCommGroup V] [Module ℂ V]
      (a : QuaternionicOrdinaryChamber s)
      (ρ : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
      (f f' : V →ₗ[ℂ] (chamberFamily t.val a).V)
      (hf : ∀ X v, f (ρ X v) = (chamberFamily t.val a).action
        (quaternionicFirstEndInclusion s m hs (endPositiveCompactInclusion X)) (f v))
      (hf' : ∀ X v, f' (ρ X v) = (chamberFamily t.val a).action
        (quaternionicFirstEndInclusion s m hs (endPositiveCompactInclusion X)) (f' v))
      (he : ∀ v, quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a (f v) =
        quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a (f' v)) :
      ∀ v, quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a
          (quaternionicFirstEndInclusion s m hs) (f v) =
        quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a
          (quaternionicFirstEndInclusion s m hs) (f' v) := by
    let q := quaternionicResidualOrdinaryParabolic 1 m (quaternionicResidualRegularParameters 1)
    let d := quaternionicFirstEndNormalizedInducingAction n m (quaternionicChamberDegrees a lam)
      (quaternionicChamberExponents a (F.exponentsAt t.val))
    let T := quaternionicFirstEndToCoinduction n m (quaternionicChamberDegrees a lam)
      (quaternionicChamberExponents a (F.exponentsAt t.val))
    intro v
    have hTv := coinduced_intertwiner_eq_of_counit q endPositiveCompactInclusion hEndPositiveCompactSpan ρ d
      (T.comp f) (T.comp f')
      (fun X w ↦ (congrArg T (hf X w)).trans
        (quaternionicFirstEndToCoinduction_action n m (quaternionicChamberDegrees a lam) (quaternionicChamberExponents a (F.exponentsAt t.val)) (endPositiveCompactInclusion X) (f w)))
      (fun X w ↦ (congrArg T (hf' X w)).trans
        (quaternionicFirstEndToCoinduction_action n m (quaternionicChamberDegrees a lam) (quaternionicChamberExponents a (F.exponentsAt t.val)) (endPositiveCompactInclusion X) (f' w)))
      (fun w ↦ (quaternionicFirstEndToCoinduction_evaluation n m (quaternionicChamberDegrees a lam) (quaternionicChamberExponents a (F.exponentsAt t.val)) (f w)).trans
        (((quaternionicChamberFibreCoordinates s m lam a).injective (he w)).trans
          (quaternionicFirstEndToCoinduction_evaluation n m (quaternionicChamberDegrees a lam) (quaternionicChamberExponents a (F.exponentsAt t.val)) (f' w)).symm)) v
    ext u
    exact (hEndCoefficientCoinduction a (f v) u).symm.trans
      ((congrArg (fun w ↦ quaternionicChamberFibreCoordinates s m lam a (w u)) hTv).trans
        (hEndCoefficientCoinduction a (f' v) u))
  have hEndPositiveCoefficientUnique (a : QuaternionicOrdinaryChamber s)
      (z z' : (chamberFamily t.val a).V)
      (hz : ∀ X, (chamberFamily t.val a).action
        (quaternionicFirstEndInclusion s m hs (endPositiveCompactInclusion X)) z = 0)
      (hz' : ∀ X, (chamberFamily t.val a).action
        (quaternionicFirstEndInclusion s m hs (endPositiveCompactInclusion X)) z' = 0)
      (he : quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a z =
        quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a z') :
      quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a
          (quaternionicFirstEndInclusion s m hs) z =
        quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a
          (quaternionicFirstEndInclusion s m hs) z' := by
    let f : ℂ →ₗ[ℂ] (chamberFamily t.val a).V := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight z
    let f' : ℂ →ₗ[ℂ] (chamberFamily t.val a).V := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight z'
    have h := hEndPositiveCompactCoefficientUnique a
      (0 : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ ℂ) f f'
      (by
        intro X c
        change (0 : ℂ) • z = (chamberFamily t.val a).action
          (quaternionicFirstEndInclusion s m hs (endPositiveCompactInclusion X)) (c • z)
        rw [zero_smul, map_smul, hz, smul_zero])
      (by
        intro X c
        change (0 : ℂ) • z' = (chamberFamily t.val a).action
          (quaternionicFirstEndInclusion s m hs (endPositiveCompactInclusion X)) (c • z')
        rw [zero_smul, map_smul, hz', smul_zero])
      (by
        intro c
        change quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a (c • z) =
          quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a (c • z')
        rw [map_smul, map_smul, he])
    simpa only [f, f', LinearMap.smulRight_apply, LinearMap.id_apply, one_smul] using h (1 : ℂ)
  let exchangeThreshold (k l : ℕ) (θ : Weight 2) : ℝ :=
    (exchangeCasimir (θ 0 : ℝ) (θ 1 : ℝ) -
      exchangeCasimir (max k l : ℕ) (min k l : ℕ)) / 2
  have hThresholdDifference (a b c d x : ℝ) (hx : a - b = x)
      (h : (a : ℂ) - b + ((c : ℂ) - d) / 2 = 0) :
      Complex.ofReal ((d - c) / 2) - x = 0 := by
    subst x
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_sub]
    apply sub_eq_zero.mpr
    symm
    simpa only [← neg_div, neg_sub] using eq_neg_of_add_eq_zero_left h
  have hExchangeAdditional (k l : ℕ) (θ : Weight 2) (hdom : θ 1 ≤ θ 0)
      (hrows : (k = 0 ∧ ((θ 0 = l ∧ θ 1 = 0) ∨ (θ 0 = l + 1 ∧ θ 1 = 1))) ∨
        (k = 1 ∧ ((θ 0 = l ∧ θ 1 = 1) ∨ (θ 0 = l + 1 ∧ θ 1 = 0))))
      (v : ℝ) (hv : (if k = 0 then ((l : ℝ) + 4) / 2 else ((l : ℝ) + 1) / 2) < v) :
      (θ 0 = max k l ∧ θ 1 = min k l) ∨
        (((exchangeThreshold k l θ : ℝ) : ℂ) - v) /
          (exchangeThreshold k l θ + v) ≠ 0 := by
    rcases hrows with ⟨rfl, hrows⟩ | ⟨rfl, hrows⟩
    · rcases hrows with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · exact Or.inl (by simpa only [zero_max, zero_min] using And.intro hA hB)
      · right
        have hκ : exchangeThreshold 0 l θ = ((l : ℝ) + 4) / 2 := by
          simp only [exchangeThreshold, hA, hB, zero_max, zero_min,
            Nat.cast_add, Nat.cast_one, Nat.cast_zero]
          exact (exchange_constants (l : ℝ)).1
        rw [hκ]
        exact (end_scalar (by positivity) (by simpa using hv)).2.2
    · rcases hrows with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · have hl : 1 ≤ l := by simpa only [hA, hB] using hdom
        exact Or.inl (by simpa only [max_eq_right hl, min_eq_left hl] using And.intro hA hB)
      · by_cases hl : l = 0
        · exact Or.inl (by simpa [hl] using And.intro hA hB)
        · right
          have hl' : 1 ≤ l := by omega
          have hκ : exchangeThreshold 1 l θ = ((l : ℝ) + 1) / 2 := by
            simp only [exchangeThreshold, hA, hB, max_eq_right hl', min_eq_left hl',
              Nat.cast_add, Nat.cast_one, Nat.cast_zero]
            exact (exchange_constants (l : ℝ)).2
          rw [hκ]
          exact (end_scalar (by positivity) (by simpa using hv)).2.2
  have hMovingOneNegative {i : Fin s} (hi : i ∈ F.moving) (hk : lam i = 1) :
      minusculeShiftDegree σ = -1 := by
    rcases hDetectingShiftCases with h | h
    · exact h.1
    · have hz := h.2 i hi
      omega
  have hPositiveMovingZero (hσ : minusculeShiftDegree σ = 1)
      {i : Fin s} (hi : i ∈ F.moving) : lam i = 0 := by
    rcases hDetectingShiftCases with h | h
    · omega
    · exact h.2 i hi
  have hFixedExchangeBounds {i j : Fin s} (hi : i ∈ F.moving) (hj : j ∉ F.moving) :
      let κ := if lam i = 0 then ((lam j : ℝ) + 4) / 2 else ((lam j : ℝ) + 1) / 2
      κ < F.exponentsAt t.val i - F.exponentsAt t.val j ∧
        κ < F.exponentsAt t.val i + F.exponentsAt t.val j := by
    by_cases hk : lam i = 0
    · simpa only [hk, if_pos] using (F.zero_line_walls t.property hi hk hj).2
    · have hk' : lam i = 1 := by have hd := F.moving_degree i hi; omega
      simpa only [hk, if_false] using
        And.intro (F.one_line_walls t.property hi hk' hj).2.1
          (F.one_line_walls t.property hi hk' hj).2.2.1
  have hMovingExchangeSum (hσ : minusculeShiftDegree σ = 1) {i j : Fin s}
      (hi : i ∈ F.moving) (hj : j ∈ F.moving) :
      ((lam j : ℝ) + 4) / 2 < F.exponentsAt t.val i + F.exponentsAt t.val j := by
    have hki := hPositiveMovingZero hσ hi
    have hkj := hPositiveMovingZero hσ hj
    simpa only [hkj, Nat.cast_zero, zero_add, show (4 : ℝ) / 2 = 2 by norm_num] using
      F.zero_moving_sum t.property hi hj hki hkj
  have hMovingOneSum {i j : Fin s} (hi : i ∈ F.moving) (hj : j ∈ F.moving)
      (hki : lam i = 1) (hkj : lam j = 1) :
      ((lam j : ℝ) + 1) / 2 < F.exponentsAt t.val i + F.exponentsAt t.val j := by
    simpa only [hkj, Nat.cast_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num] using
      F.one_moving_sum t.property hi hj hki hkj
  have hMovingExchangeRegular {i j : Fin s} (hi : i ∈ F.moving) (hj : j ∈ F.moving)
      (θ : Weight 2) (hdom : θ 1 ≤ θ 0)
      (hrows : (lam i = 0 ∧ ((θ 0 = lam j ∧ θ 1 = 0) ∨ (θ 0 = lam j + 1 ∧ θ 1 = 1))) ∨
        (lam i = 1 ∧ ((θ 0 = lam j ∧ θ 1 = 1) ∨ (θ 0 = lam j + 1 ∧ θ 1 = 0))))
      (hminus : lam i = 0 → minusculeShiftDegree σ = -1 → θ 0 = lam j ∧ θ 1 = 0) :
      (θ 0 = max (lam i) (lam j) ∧ θ 1 = min (lam i) (lam j)) ∨
        (((exchangeThreshold (lam i) (lam j) θ : ℝ) : ℂ) -
            (F.exponentsAt t.val i + F.exponentsAt t.val j)) /
          (exchangeThreshold (lam i) (lam j) θ +
            (F.exponentsAt t.val i + F.exponentsAt t.val j)) ≠ 0 := by
    rw [← Complex.ofReal_add]
    by_cases hk : lam i = 0
    · by_cases hneg : minusculeShiftDegree σ = -1
      · exact Or.inl (by simpa only [hk, zero_max, zero_min] using hminus hk hneg)
      · have hpos : minusculeShiftDegree σ = 1 := by
          rcases hDetectingShiftCases with h | h
          · exact False.elim (hneg h.1)
          · exact h.1
        apply hExchangeAdditional (lam i) (lam j) θ hdom hrows
          (F.exponentsAt t.val i + F.exponentsAt t.val j)
        simpa only [hk, if_pos] using hMovingExchangeSum hpos hi hj
    · have hk' : lam i = 1 := by have hd := F.moving_degree i hi; omega
      by_cases hl : lam j = 0
      · left
        rcases hrows with ⟨hzero, _⟩ | ⟨_, hrows⟩
        · exact False.elim (hk hzero)
        · rcases hrows with ⟨hA, hB⟩ | ⟨hA, hB⟩
          · omega
          · simpa [hk', hl] using And.intro hA hB
      · have hl' : lam j = 1 := by have hd := F.moving_degree j hj; omega
        apply hExchangeAdditional (lam i) (lam j) θ hdom hrows
          (F.exponentsAt t.val i + F.exponentsAt t.val j)
        simpa only [hk, if_false] using hMovingOneSum hi hj hk' hl'
  have hEndScalar {i : Fin s} (hi : i ∈ F.moving) :
      let κ := if lam i = 0 then (m : ℝ) + 3 / 2 else (m : ℝ)
      ((κ : ℂ) - F.exponentsAt t.val i) / (κ + F.exponentsAt t.val i) ≠ 0 := by
    by_cases hk : lam i = 0
    · simpa only [hk, if_pos] using
        (end_scalar (by positivity) (F.zero_line_end_wall t.property hi hk)).2.2
    · have hk' : lam i = 1 := by have hd := F.moving_degree i hi; omega
      simpa only [hk, if_false] using
        (end_scalar (Nat.cast_nonneg m) (F.one_line_end_wall t.property hi hk')).2.2
  have hActiveRootCases (p q : Fin s ⊕ Fin s) (hζ : ζ p < ζ q) :
      (∃ i j, p = Sum.inl i ∧ q = Sum.inl j ∧ i ∉ F.moving ∧ j ∈ F.moving) ∨
        (∃ i j, p = Sum.inr i ∧ q = Sum.inr j ∧ i ∈ F.moving ∧ j ∉ F.moving) ∨
        (∃ i j, p = Sum.inr i ∧ q = Sum.inl j ∧ (i ∈ F.moving ∨ j ∈ F.moving)) := by
    rcases p with i | i <;> rcases q with j | j
    · have h : i ∉ F.moving ∧ j ∈ F.moving := by
        by_cases hi : i ∈ F.moving <;> by_cases hj : j ∈ F.moving <;>
          norm_num [ζ, OrdinaryInduction.splitDiagonalWeights, hi, hj] at hζ <;> simp [hi, hj]
      exact Or.inl ⟨i, j, rfl, rfl, h⟩
    · exfalso
      by_cases hi : i ∈ F.moving <;> by_cases hj : j ∈ F.moving <;>
        norm_num [ζ, OrdinaryInduction.splitDiagonalWeights, hi, hj] at hζ
    · right
      right
      refine ⟨i, j, rfl, rfl, ?_⟩
      by_contra! h
      simp [ζ, OrdinaryInduction.splitDiagonalWeights, h.1, h.2] at hζ
    · have h : i ∈ F.moving ∧ j ∉ F.moving := by
        by_cases hi : i ∈ F.moving <;> by_cases hj : j ∈ F.moving <;>
          norm_num [ζ, OrdinaryInduction.splitDiagonalWeights, hi, hj] at hζ <;> simp [hi, hj]
      exact Or.inr (Or.inl ⟨i, j, rfl, rfl, h⟩)
  have hActiveParameter (p q : Fin s ⊕ Fin s) (hpq : ζ p < ζ q) :
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt t.val) p ≤
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt t.val) q := by
    rcases hActiveRootCases p q hpq with
      ⟨i, j, rfl, rfl, hi, hj⟩ | ⟨i, j, rfl, rfl, hi, hj⟩ | ⟨i, j, rfl, rfl, _⟩
    · exact (F.moving_above_fixed t.property hj hi).le
    · exact neg_le_neg (F.moving_above_fixed t.property hi hj).le
    · exact (neg_nonpos.mpr (F.exponentsAt_nonnegative t.property i)).trans
        (F.exponentsAt_nonnegative t.property j)
  have hGalleryCrossing (i : Fin galleryLength) (p q : Fin s ⊕ Fin s)
      (hpq : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (galleryRow (gallerySamples i.castSucc)) p <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (galleryRow (gallerySamples i.castSucc)) q)
      (hqp : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (galleryRow (gallerySamples i.succ)) q <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (galleryRow (gallerySamples i.succ)) p) :
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (galleryTimes i)) p =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (galleryTimes i)) q := by
    rcases lt_trichotomy
        (OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (galleryTimes i)) p)
        (OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (galleryTimes i)) q) with
      h | h | h
    · exact False.elim (not_lt_of_gt hqp ((hGalleryWalls i).2.2 p q h).2)
    · exact h
    · exact False.elim (not_lt_of_gt hpq ((hGalleryWalls i).2.2 q p h).1)
  have hGalleryStepRegular (i : Fin galleryLength) :
      KS.regular t.val (galleryChamber i.castSucc) (galleryChamber i.succ) := by
    apply hKSforward
    intro p q hpq hqp
    have hleft := (hGalleryChamber i.castSucc p q).mp hpq
    have hright := (hGalleryChamber i.succ q p).mp hqp
    exact hActiveParameter p q
      (hGalleryWallActive i p q hleft (hGalleryCrossing i p q hleft hright))
  have hGalleryWallWitness (i : Fin galleryLength) :
      ∃ p q : Fin s ⊕ Fin s,
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
            (galleryRow (gallerySamples i.castSucc)) p <
          OrdinaryInduction.splitDiagonalWeights (R := ℝ)
            (galleryRow (gallerySamples i.castSucc)) q ∧
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (galleryTimes i)) p =
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (galleryTimes i)) q ∧
        ζ p < ζ q := by
    obtain ⟨p, q, hpq, hc⟩ := ((hGalleryTimes (galleryTimes i)).mp ⟨i, rfl⟩).2
    have hne : p ≠ q := fun h ↦ hpq (congrArg
      (OrdinaryInduction.splitDiagonalWeights (R := ℝ) galleryStart) h)
    rcases lt_or_gt_of_ne ((hGallerySamples i.castSucc).2.ne hne) with h | h
    · exact ⟨p, q, h, hc, hGalleryWallActive i p q h hc⟩
    · exact ⟨q, p, h, hc.symm, hGalleryWallActive i q p h hc.symm⟩
  have hGalleryRegular (i j : Fin (galleryLength + 1)) (hij : i ≤ j) :
      KS.regular t.val (galleryChamber i) (galleryChamber j) :=
    KS.regular_of_adjacent hKScomposition t.val galleryChamber hGalleryStepRegular i j hij
  letI chamberCoaction (a : QuaternionicOrdinaryChamber s) := (chamberFamily t.val a).coaction
  let multiplicityPost (a b : QuaternionicOrdinaryChamber s) (h : KS.regular t.val a b) :=
    RationalComodule.postcompose (U := Fin τ.dim → ℂ)
      (GKModule.toComoduleHom (GKModule.morphism_intertwines (KS.operator t.val a b h)))
  let galleryMultiplicity (i : Fin (galleryLength + 1)) :=
    TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val (galleryChamber i)).V
  let galleryPost (i j : Fin (galleryLength + 1)) (hij : i ≤ j) :
      galleryMultiplicity i →ₗ[ℂ] galleryMultiplicity j :=
    multiplicityPost (galleryChamber i) (galleryChamber j) (hGalleryRegular i j hij)
  let endPositiveLineReindex := finCongr (Nat.add_comm m 1)
  let endPositiveBasisReindex := Equiv.sumCongr endPositiveLineReindex endPositiveLineReindex
  let endPositiveToStandard : endPositiveDefining ≃ₗ[ℂ] (Fin (m + 1) ⊕ Fin (m + 1) → ℂ) :=
    LinearEquiv.funCongrLeft ℂ ℂ endPositiveBasisReindex
  have hEndPositiveToStandardAction
      (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) (v : endPositiveDefining) :
      endPositiveToStandard (minusculeDefiningLieHom (endPositiveStandardEquiv X) v) =
        minusculeDefiningLieHom X (endPositiveToStandard v) := by
    have h := LinearMap.congr_fun
      (Matrix.mulVecLin_reindex endPositiveBasisReindex endPositiveBasisReindex X.val) v
    change minusculeDefiningLieHom (endPositiveStandardEquiv X) v =
      endPositiveToStandard.symm (minusculeDefiningLieHom X (endPositiveToStandard v)) at h
    exact (congrArg endPositiveToStandard h).trans (endPositiveToStandard.apply_symm_apply _)
  have hEndPositiveSingle (j : Fin (m + 1) ⊕ Fin (m + 1)) :
      endPositiveToStandard (Pi.single (endPositiveBasisReindex j) 1) = Pi.single j 1 := by
    funext i
    change (Pi.single (endPositiveBasisReindex j) 1 : endPositiveDefining)
      (endPositiveBasisReindex i) = _
    simp only [Pi.single_apply, endPositiveBasisReindex.injective.eq_iff]
  have hEndPositiveFirstE :
      endPositiveToStandard (endPositiveE 0) = endDefiningLine ((1, 0) : ℂ × ℂ) := by
    rw [hEndDefiningLinePositive]
    exact hEndPositiveSingle (.inl 0)
  have hEndPositiveFirstF :
      endPositiveToStandard (endPositiveF 0) = endDefiningLine ((0, 1) : ℂ × ℂ) := by
    rw [hEndDefiningLineNegative]
    exact hEndPositiveSingle (.inr 0)
  have hEndNegativeSignRaising :
      exchangeSignLieEquiv (Fin 1) (-minusculeLongRoot 0) =
        minusculeLineLieHom (0 : Fin 1) (TauCeti.slFinTwoBasis ℂ 0) := by
    rw [minusculeLineLieHom_basis]
    apply Subtype.ext
    rw [exchangeSignLieEquiv_val]
    simp [symplecticSignMatrix, minusculeLongRoot, SectionFour.symplecticUpper,
      Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply]
  have hEndNegativeSignCartan :
      exchangeSignLieEquiv (Fin 1) (-endNegativeH) =
        -minusculeLineLieHom (0 : Fin 1) (TauCeti.slFinTwoBasis ℂ 2) := by
    rw [minusculeLineLieHom_basis]
    apply Subtype.ext
    rw [exchangeSignLieEquiv_val]
    let H := SectionFour.symplecticLeviMatrix (Matrix.diagonal (Pi.single (0 : Fin 1) (1 : ℂ)))
    change symplecticSignMatrix (Fin 1) ℂ * (-H) * symplecticSignMatrix (Fin 1) ℂ = -H
    simp only [H, symplecticSignMatrix, SectionFour.symplecticLeviMatrix,
      Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply]
    simp
  have hCommutingHighest {T : Type} [AddCommGroup T] [Module ℂ T] [Module.Finite ℂ T]
      [Nontrivial T] (P : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ T)
      (Q : LieAlgebra.Symplectic.sp (Fin 1) ℂ →ₗ⁅ℂ⁆ Module.End ℂ T)
      (hcommute : ∀ X Y, Commute (P X) (Q Y)) :
      ∃ ξ : Weight (m + 1), Antitone ξ ∧ ∃ r : ℕ, ∃ u : T, u ≠ 0 ∧
        (∀ H : minusculeCartan (I := Fin (m + 1)), P H.val u =
          minusculeRowWeight (fun j ↦ (ξ j : ℂ)) H • u) ∧
        (∀ X : minusculePositiveAlgebra m, P X.val u = 0) ∧
        (∀ H : minusculeCartan (I := Fin 1), Q H.val u =
          minusculeRowWeight (fun _ : Fin 1 ↦ (r : ℂ)) H • u) ∧
        (∀ X : minusculePositiveAlgebra 0, Q X.val u = 0) := by
    letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) T :=
      LieRingModule.compLieHom T P
    letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) T :=
      LieModule.compLieHom T P
    obtain ⟨ξ, hξ, v, hv⟩ := exists_symplectic_dominant_highest_vector m (M := T)
    have hcartan (H : minusculeCartan (I := Fin (m + 1))) : P H.val v =
        minusculeRowWeight (fun j ↦ (ξ j : ℂ)) H • v :=
      (LieModule.mem_weightSpace _ _).mp hv.2.1 H
    have hnil (X : minusculePositiveAlgebra m) : P X.val v = 0 :=
      hv.2.2 X.val X.property
    letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin 1) ℂ) T := LieRingModule.compLieHom T Q
    letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin 1) ℂ) T := LieModule.compLieHom T Q
    let positiveEnd (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) :
        T →ₗ⁅ℂ,LieAlgebra.Symplectic.sp (Fin 1) ℂ⁆ T :=
      { P X with map_lie' := fun {Y u} ↦
          congrArg (fun A : Module.End ℂ T ↦ A u) (hcommute X Y).eq }
    let K : LieSubmodule ℂ (LieAlgebra.Symplectic.sp (Fin 1) ℂ) T :=
      (⨅ H : minusculeCartan (I := Fin (m + 1)),
        (positiveEnd H.val -
          (minusculeRowWeight (fun j ↦ (ξ j : ℂ)) H) • LieModuleHom.id).ker) ⊓
        (⨅ X : minusculePositiveAlgebra m, (positiveEnd X.val).ker)
    have hKmem (u : T) : u ∈ K ↔
        (∀ H : minusculeCartan (I := Fin (m + 1)), P H.val u =
          minusculeRowWeight (fun j ↦ (ξ j : ℂ)) H • u) ∧
          (∀ X : minusculePositiveAlgebra m, P X.val u = 0) := by
      simp only [K, LieSubmodule.mem_inf, LieSubmodule.mem_iInf, LieModuleHom.mem_ker]
      change ((∀ H : minusculeCartan (I := Fin (m + 1)), P H.val u -
        minusculeRowWeight (fun j ↦ (ξ j : ℂ)) H • u = 0) ∧
          (∀ X : minusculePositiveAlgebra m, P X.val u = 0)) ↔ _
      simp only [sub_eq_zero]
    have hvK : v ∈ K := (hKmem v).mpr ⟨hcartan, hnil⟩
    letI : Nontrivial K := ⟨⟨⟨v, hvK⟩, 0, by
      intro he
      exact hv.1 (congrArg Subtype.val he)⟩⟩
    letI : Module.Finite ℂ K := Module.Finite.of_injective K.incl.toLinearMap Subtype.val_injective
    obtain ⟨ζ, _, u, hu⟩ := exists_symplectic_dominant_highest_vector 0 (M := K)
    refine ⟨ξ, hξ, ζ 0, u.val, ?_, ((hKmem u.val).mp u.property).1,
      ((hKmem u.val).mp u.property).2, ?_, ?_⟩
    · intro hzero
      exact hu.1 (Subtype.ext hzero)
    · intro H
      have h := congrArg Subtype.val ((LieModule.mem_weightSpace _ _).mp hu.2.1 H)
      change Q H.val u.val = minusculeRowWeight (fun j : Fin 1 ↦ (ζ j : ℂ)) H • u.val at h
      have hrow : (fun j : Fin 1 ↦ (ζ j : ℂ)) = fun _ : Fin 1 ↦ (ζ 0 : ℂ) := by
        funext j
        exact congrArg (fun i ↦ (ζ i : ℂ)) (Subsingleton.elim j 0)
      rw [hrow] at h
      exact h
    · intro X
      exact congrArg Subtype.val (hu.2.2 X.val X.property)
  have hZeroHighestFixed {T : Type} [AddCommGroup T] [Module ℂ T] [Module.Finite ℂ T]
      (P : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ T) :
      ∀ u : T, u ≠ 0 →
        (∀ H : minusculeCartan (I := Fin (m + 1)), P H.val u = 0) →
        (∀ X : minusculePositiveAlgebra m, P X.val u = 0) →
        ∀ X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ, P X u = 0 := by
    intro u hu hcartan hnil
    let g := LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ
    letI : LieRingModule g T := LieRingModule.compLieHom T P
    letI : LieModule ℂ g T := LieModule.compLieHom T P
    have hhighest : IsHighestWeightVector (minusculeCartan (I := Fin (m + 1)))
        (minusculePositiveAlgebra m) 0 u := by
      refine ⟨hu, (LieModule.mem_weightSpace _ _).mpr ?_, ?_⟩
      · intro H
        rw [LinearMap.zero_apply, zero_smul]
        exact hcartan H
      · intro X hX
        exact hnil ⟨X, hX⟩
    let N := LieSubmodule.lieSpan ℂ g {u}
    let uN : N := ⟨u, LieSubmodule.subset_lieSpan (Set.mem_singleton _)⟩
    letI : Module.Finite ℂ N := Module.Finite.of_injective N.incl.toLinearMap Subtype.val_injective
    letI : LieModule.IsIrreducible ℂ g N := isIrreducible_lieSpan_symplectic_highest 0 u hhighest
    have hhighestN : IsHighestWeightVector (minusculeCartan (I := Fin (m + 1)))
        (minusculePositiveAlgebra m) 0 uN :=
      highestWeightVector_of_injective_lieHom _ _ _ N.incl
        (fun _ _ he ↦ Subtype.ext he) uN hhighest
    obtain ⟨_, _, H, _, _, hregular, hpositive⟩ := exists_minusculePositiveAlgebra m
    have hroot : IsHighestWeightVector (minusculeCartan (I := Fin (m + 1)))
        (positiveRootSubalgebra (minusculeCartan (I := Fin (m + 1))) H) 0 uN :=
      hpositive ▸ hhighestN
    obtain ⟨e, _, hzero⟩ := exists_linearEquiv_of_highestWeight_zero _ H hregular uN hroot
    intro X
    have hz : ⁅X, uN⁆ = 0 := e.injective ((hzero X uN).trans (e.map_zero).symm)
    exact congrArg Subtype.val hz
  have hLeftFactorFixed {A B T : Type} [LieRing A] [LieAlgebra ℂ A]
      [LieRing B] [LieAlgebra ℂ B] [AddCommGroup T] [Module ℂ T]
      [LieRingModule (A × B) T] [LieModule ℂ (A × B) T] [LieModule.IsIrreducible ℂ (A × B) T]
      (u : T) (hu : u ≠ 0) (hfixed : ∀ X : A, ⁅(X, (0 : B)), u⁆ = 0) :
      ∀ (X : A) (v : T), ⁅(X, (0 : B)), v⁆ = 0 := by
    let K : LieSubmodule ℂ (A × B) T :=
      { carrier := {v | ∀ X : A, ⁅(X, (0 : B)), v⁆ = 0}
        zero_mem' := fun _ ↦ lie_zero _
        add_mem' := fun {v w} hv hw X ↦ by rw [lie_add, hv X, hw X, add_zero]
        smul_mem' := fun c v hv X ↦ by rw [lie_smul, hv X, smul_zero]
        lie_mem := by
          intro Y v hv X
          have he : ⁅(X, (0 : B)), Y⁆ = (⁅X, Y.1⁆, (0 : B)) :=
            Prod.ext rfl (zero_lie Y.2)
          rw [leibniz_lie, he, hv _, hv _, lie_zero, add_zero] }
    have huK : u ∈ K := hfixed
    have hKne : K ≠ ⊥ := fun he ↦ hu ((LieSubmodule.mem_bot u).mp (he ▸ huK))
    have hKtop : K = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top K).resolve_left hKne
    intro X v
    have hv : v ∈ K := hKtop.symm ▸ (LieSubmodule.mem_top v)
    exact hv X
  have hPositiveTotalAction {T : Type} [AddCommGroup T] [Module ℂ T]
      (R : (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ × LieAlgebra.Symplectic.sp (Fin 1) ℂ)
        →ₗ⁅ℂ⁆ Module.End ℂ T) (ξ : Weight (m + 1)) (u : T)
      (hc : ∀ H : minusculeCartan (I := Fin (m + 1)), R (endPositiveStandardEquiv H.val, 0) u =
        minusculeRowWeight (fun j ↦ (ξ j : ℂ)) H • u) :
      R ((minusculeDiagonal (fun _ : Fin (1 + m) ↦ (1 : ℂ))).val, 0) u =
        ((∑ j, ξ j : ℕ) : ℂ) • u := by
    have h := hc (minusculeDiagonal (fun _ ↦ 1))
    simp only [endPositiveStandardEquiv, symplecticCoordinateLieEquiv_diagonal,
      minusculeRowWeight_diagonal, mul_one, Nat.cast_sum] at h ⊢
    exact h
  have hScalarOnDefining {T : Type} [AddCommGroup T] [Module ℂ T]
      (P : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ T)
      (Q : LieAlgebra.Symplectic.sp (Fin 1) ℂ →ₗ⁅ℂ⁆ Module.End ℂ T)
      (hcomm : ∀ X Y, Commute (P X) (Q Y)) :
      ∀ (j : (Fin (m + 1) ⊕ Fin (m + 1) → ℂ) →ₗ[ℂ] T),
        (∀ (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) v,
          j (X.val.mulVec v) = P X (j v)) →
        ∀ (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) (c : ℂ),
          Q Y (j (Pi.single (Sum.inl (0 : Fin (m + 1))) (1 : ℂ))) = c • j (Pi.single (Sum.inl (0 : Fin (m + 1))) (1 : ℂ)) →
          ∀ v, Q Y (j v) = c • j v := by
    intro j hj Y c hhighest
    let g := LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ
    let U := (Fin (m + 1) ⊕ Fin (m + 1) → ℂ)
    letI : LieRingModule g U := LieRingModule.compLieHom U minusculeDefiningLieHom
    letI : LieModule ℂ g U := LieModule.compLieHom U minusculeDefiningLieHom
    let f : U →ₗ[ℂ] T := (Q Y - c • LinearMap.id).comp j
    have hf (X : g) (v : U) : f (X.val.mulVec v) = P X (f v) := by
      have hc := LinearMap.congr_fun (hcomm X Y).eq (j v)
      change P X (Q Y (j v)) = Q Y (P X (j v)) at hc
      change Q Y (j (X.val.mulVec v)) - c • j (X.val.mulVec v) =
        P X (Q Y (j v) - c • j v)
      rw [hj, map_sub, map_smul, hc]
    let K : LieSubmodule ℂ g U :=
      { f.ker with
        lie_mem := by
          intro X v hv
          change f (X.val.mulVec v) = 0
          rw [hf]
          change f v = 0 at hv
          rw [hv, map_zero] }
    have hmem : (Pi.single (Sum.inl (0 : Fin (m + 1))) (1 : ℂ) : U) ∈ K := by
      change Q Y (j (Pi.single (Sum.inl (0 : Fin (m + 1))) (1 : ℂ))) - c • j (Pi.single (Sum.inl (0 : Fin (m + 1))) (1 : ℂ)) = 0
      exact sub_eq_zero.mpr hhighest
    have hspan : LieSubmodule.lieSpan ℂ g {(Pi.single (Sum.inl (0 : Fin (m + 1))) (1 : ℂ) : U)} ≤ K :=
      LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hmem)
    rw [minusculeDefining_lieSpan_basis_eq_top (0 : Fin (m + 1))] at hspan
    intro v
    have hv : v ∈ K := hspan (LieSubmodule.mem_top v)
    exact sub_eq_zero.mp hv
  set_option synthInstance.maxHeartbeats 200000 in
  have hGalleryAdjacentDetecting (i : Fin galleryLength) :
      Function.Injective (galleryPost i.castSucc i.succ (Nat.le_succ i.val)) := by
    letI : AddCommGroup (galleryMultiplicity i.castSucc) := Module.addCommMonoidToAddCommGroup ℂ
    letI : AddCommGroup (galleryMultiplicity i.succ) := Module.addCommMonoidToAddCommGroup ℂ
    refine (injective_iff_map_eq_zero (galleryPost i.castSucc i.succ (Nat.le_succ i.val))).mpr ?_
    intro kernelMap hKernelMap
    by_contra hKernelNonzero
    have hKernel : galleryPost i.castSucc i.succ (Nat.le_succ i.val) kernelMap = 0 :=
      hKernelMap
    have hKernelPoint (z : Fin τ.dim → ℂ) :
        GKModule.linearMap (KS.operator t.val (galleryChamber i.castSucc)
          (galleryChamber i.succ) (hGalleryRegular i.castSucc i.succ (Nat.le_succ i.val)))
            (kernelMap z) = 0 :=
      congrArg (fun f : galleryMultiplicity i.succ ↦ f z) hKernel
    letI := δ.action
    obtain ⟨lowestMap, normalizingScalar, hLowestMap, hNormalizingScalar,
        hLowestFrobeniusSurjective, hLowestNormalized⟩ :=
      hLowestFrobeniusNormalized (galleryChamber i.castSucc) (galleryChamber i.succ) (hGalleryStepRegular i)
    have hLowestAtUnitSurjective : Function.Surjective
        (fun v : Fin δ.dim → ℂ ↦ quaternionicChamberEvaluation s m lam (F.exponentsAt t.val)
          (galleryChamber i.castSucc) (lowestMap v)) := by
      exact Function.Surjective.of_comp
        (g := (pointRepresentation δ.action) (chamberCompactReordering (galleryChamber i.castSucc)))
        hLowestFrobeniusSurjective
    have hNormalizedKernelPoint (z : Fin τ.dim → ℂ) :
        GKModule.linearMap (normalizingScalar⁻¹ • KS.operator t.val (galleryChamber i.castSucc)
          (galleryChamber i.succ) (hGalleryStepRegular i)) (kernelMap z) = 0 := by
      change normalizingScalar⁻¹ • GKModule.linearMap
        (KS.operator t.val (galleryChamber i.castSucc) (galleryChamber i.succ)
          (hGalleryStepRegular i)) (kernelMap z) = 0
      rw [hKernelPoint, smul_zero]
    have hNormalizedKernelStable (X : g)
        (v : (chamberFamily t.val (galleryChamber i.castSucc)).V) :
        let A := normalizingScalar⁻¹ • KS.operator t.val (galleryChamber i.castSucc)
          (galleryChamber i.succ) (hGalleryStepRegular i)
        GKModule.linearMap A v = 0 →
          GKModule.linearMap A ((chamberFamily t.val (galleryChamber i.castSucc)).action X v) = 0 := by
      intro A hv
      let D := (chamberFamily t.val (galleryChamber i.succ)).action X
      exact ((GKModule.morphism_intertwines A).1 X v).trans
        ((congrArg D hv).trans D.map_zero)
    have hNormalizedRestrictionKernel {l : Type} [LieRing l] [LieAlgebra ℂ l]
        (j : l →ₗ⁅ℂ⁆ g)
        (hlocal : (quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val
            (galleryChamber i.castSucc) j).ker ≤
          ((quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val
            (galleryChamber i.succ) j).comp
            (GKModule.linearMap (KS.operator t.val (galleryChamber i.castSucc)
              (galleryChamber i.succ) (hGalleryStepRegular i)))).ker) :
        let R := quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val
          (galleryChamber i.castSucc) j
        let J := quaternionicChamberRestrictionOperator s m lam F.exponentsAt t.val
          (galleryChamber i.castSucc) (galleryChamber i.succ)
          (KS.operator t.val (galleryChamber i.castSucc) (galleryChamber i.succ)
            (hGalleryStepRegular i)) j hlocal
        ∀ z : (chamberFamily t.val (galleryChamber i.castSucc)).V,
          GKModule.linearMap (normalizingScalar⁻¹ • KS.operator t.val (galleryChamber i.castSucc)
            (galleryChamber i.succ) (hGalleryStepRegular i)) z = 0 →
          ((normalizingScalar⁻¹ • J) (R.rangeRestrict z)).val 1 = 0 := by
      intro R J z hz
      let T := quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val
        (galleryChamber i.succ) j
      exact LinearMap.congr_fun ((hRestrictionOperatorScaledEvaluation j
        (galleryChamber i.castSucc) (galleryChamber i.succ) (hGalleryStepRegular i)
        hlocal normalizingScalar⁻¹ z).trans ((congrArg T hz).trans T.map_zero)) 1
    obtain ⟨wallP, wallQ, hWallOrder, hWallCollision, hWallActive⟩ := hGalleryWallWitness i
    have hWallDistinct : wallP ≠ wallQ := fun h ↦ (ne_of_lt hWallOrder)
      (congrArg (OrdinaryInduction.splitDiagonalWeights (R := ℝ)
        (galleryRow (gallerySamples i.castSucc))) h)
    have hWallSupport (p q : Fin s ⊕ Fin s) (hpq : p ≠ q)
        (hc : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
            (galleryRow (galleryTimes i)) p =
          OrdinaryInduction.splitDiagonalWeights (R := ℝ)
            (galleryRow (galleryTimes i)) q) :=
      hGallerySingleWall (galleryTimes i) wallP wallQ p q hWallDistinct hpq
        hWallCollision hc
    have hWallBlocks := signedFlagWall_absolute_blocks hWallDistinct hWallCollision hWallSupport
    have hWallHasMovingLine : Sum.elim id id wallP ∈ F.moving ∨
        Sum.elim id id wallQ ∈ F.moving := by
      rcases hActiveRootCases wallP wallQ hWallActive with
        ⟨j, k, rfl, rfl, _, hk⟩ | ⟨j, k, rfl, rfl, hj, _⟩ |
          ⟨j, k, rfl, rfl, h⟩
      · exact Or.inr hk
      · exact Or.inl hj
      · exact h
    let wallU := Sum.elim id id wallP
    let wallV := Sum.elim id id wallQ
    have hWallRight := hGalleryRootRight i wallP wallQ hWallOrder hWallCollision
    have hOtherAbsoluteOrder (j k : Fin s)
        (hother : (j ≠ wallU ∧ j ≠ wallV) ∨ (k ≠ wallU ∧ k ≠ wallV)) :
        |galleryRow (gallerySamples i.castSucc) j| < |galleryRow (gallerySamples i.castSucc) k| ↔
          |galleryRow (gallerySamples i.succ) j| < |galleryRow (gallerySamples i.succ) k| := by
      by_cases hjk : j = k
      · simp only [hjk, lt_self_iff_false]
      have hne : |galleryRow (galleryTimes i) j| ≠ |galleryRow (galleryTimes i) k| := by
        intro he
        rcases (hWallBlocks.2 j k).mp he with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hjk h
        · rcases hother with h | h
          · exact h.1 rfl
          · exact h.2 rfl
        · rcases hother with h | h
          · exact h.2 rfl
          · exact h.1 rfl
      rcases lt_or_gt_of_ne hne with h | h
      · exact iff_of_true (hGalleryAbsoluteRefinements i j k h).1
          (hGalleryAbsoluteRefinements i j k h).2
      · exact iff_of_false (not_lt_of_gt (hGalleryAbsoluteRefinements i k j h).1)
          (not_lt_of_gt (hGalleryAbsoluteRefinements i k j h).2)
    have hOtherPositions (j k : Fin s)
        (hother : (j ≠ wallU ∧ j ≠ wallV) ∨ (k ≠ wallU ∧ k ≠ wallV)) :
        (galleryChamber i.castSucc).1 j < (galleryChamber i.castSucc).1 k ↔
          (galleryChamber i.succ).1 j < (galleryChamber i.succ).1 k := by
      exact (hGalleryPositionOrder i.castSucc j k).trans
        ((hOtherAbsoluteOrder j k hother).trans (hGalleryPositionOrder i.succ j k).symm)
    have hWallSignStable (j : Fin s) (hj : galleryRow (galleryTimes i) j ≠ 0) :
        (0 < quaternionicChamberGrading (galleryChamber i.castSucc) j ↔
          0 < quaternionicChamberGrading (galleryChamber i.succ) j) := by
      have hs := hGallerySignRefinement i (.inl j) hj
      exact (hSignedOrderSign _ _ (hGalleryChamber i.castSucc) j).trans
        (hs.1.trans (hs.2.symm.trans (hSignedOrderSign _ _ (hGalleryChamber i.succ) j).symm))
    have hWallGradeStable (j : Fin s) (hj : galleryRow (galleryTimes i) j ≠ 0)
        (hpos : (galleryChamber i.castSucc).1 j = (galleryChamber i.succ).1 j) :
        quaternionicChamberGrading (galleryChamber i.castSucc) j =
          quaternionicChamberGrading (galleryChamber i.succ) j := by
      apply hRealAbsSignEq
      · rw [hChamberGradeAbs, hChamberGradeAbs, hpos]
      · exact hWallSignStable j hj
    have hEndChamberIdentity (hEnd : wallU = wallV) :
        (galleryChamber i.castSucc).1 wallU = 0 ∧ wallU ∈ F.moving ∧
          (galleryChamber i.castSucc).2 0 = 1 ∧
          galleryChamber i.succ = quaternionicFirstEndChamber s (galleryChamber i.castSucc) := by
      have hpositions : (galleryChamber i.castSucc).1 = (galleryChamber i.succ).1 := by
        apply hPermutationOrderUnique
        intro j k
        by_cases hj : j = wallU
        · by_cases hk : k = wallU
          · simp only [hj, hk, lt_self_iff_false]
          · exact hOtherPositions j k (Or.inr ⟨hk, fun h ↦ hk (h.trans hEnd.symm)⟩)
        · exact hOtherPositions j k (Or.inl ⟨hj, fun h ↦ hj (h.trans hEnd.symm)⟩)
      have hzero : galleryRow (galleryTimes i) wallU = 0 :=
        (hWallBlocks.1 wallU).mpr ⟨hEnd, rfl⟩
      have hnonzero (j : Fin s) (hj : j ≠ wallU) : galleryRow (galleryTimes i) j ≠ 0 :=
        fun h ↦ hj ((hWallBlocks.1 j).mp h).2
      have hfirst : (galleryChamber i.castSucc).1 wallU = 0 := by
        by_contra hu
        let k := (galleryChamber i.castSucc).1.symm (0 : Fin s)
        have hk : (galleryChamber i.castSucc).1 k = 0 :=
          (galleryChamber i.castSucc).1.apply_symm_apply 0
        have hku : k ≠ wallU := fun h ↦ hu
          ((congrArg (galleryChamber i.castSucc).1 h).symm.trans hk)
        have hwall : |galleryRow (galleryTimes i) wallU| < |galleryRow (galleryTimes i) k| := by
          rw [hzero, abs_zero]
          exact abs_pos.mpr (hnonzero k hku)
        have hleft := (hGalleryAbsoluteRefinements i wallU k hwall).1
        have hposition := (hGalleryPositionOrder i.castSucc wallU k).mpr hleft
        rw [hk] at hposition
        exact (not_lt_of_ge (Fin.zero_le _)) hposition
      have hmove : wallU ∈ F.moving := by
        rcases hWallHasMovingLine with h | h
        · exact h
        · exact hEnd.symm ▸ h
      have hsigned : wallP = Sum.inr wallU ∧ wallQ = Sum.inl wallU := by
        rcases hActiveRootCases wallP wallQ hWallActive with
          ⟨j, k, rfl, rfl, hj, hk⟩ | ⟨j, k, rfl, rfl, hj, hk⟩ |
            ⟨j, k, rfl, rfl, _⟩
        · change j = k at hEnd
          exact False.elim (hj (hEnd.symm ▸ hk))
        · change j = k at hEnd
          exact False.elim (hk (hEnd ▸ hj))
        · change j = k at hEnd
          subst k
          exact ⟨rfl, rfl⟩
      have hsource : 0 < quaternionicChamberGrading (galleryChamber i.castSucc) wallU := by
        have ho := (hGalleryChamber i.castSucc (.inr wallU) (.inl wallU)).mpr
          (by simpa only [hsigned.1, hsigned.2] using hWallOrder)
        change -quaternionicChamberGrading (galleryChamber i.castSucc) wallU <
          quaternionicChamberGrading (galleryChamber i.castSucc) wallU at ho
        linarith
      have hunit : (galleryChamber i.castSucc).2 0 = 1 := by
        rcases Int.units_eq_one_or ((galleryChamber i.castSucc).2 0) with hu | hu
        · exact hu
        · have h := hsource
          norm_num [quaternionicChamberGrading, hfirst, hu] at h
      have htarget : quaternionicChamberGrading (galleryChamber i.succ) wallU < 0 := by
        have ho := (hGalleryChamber i.succ (.inl wallU) (.inr wallU)).mpr
          (by simpa only [hsigned.1, hsigned.2] using hWallRight)
        change quaternionicChamberGrading (galleryChamber i.succ) wallU <
          -quaternionicChamberGrading (galleryChamber i.succ) wallU at ho
        linarith
      have hflip : quaternionicChamberGrading (galleryChamber i.succ) wallU =
          -quaternionicChamberGrading (galleryChamber i.castSucc) wallU := by
        have h : |quaternionicChamberGrading (galleryChamber i.succ) wallU| =
            |quaternionicChamberGrading (galleryChamber i.castSucc) wallU| := by
          rw [hChamberGradeAbs, hChamberGradeAbs, hpositions]
        rw [abs_of_neg htarget, abs_of_pos hsource] at h
        linarith
      have hend (j : Fin s) :
          quaternionicChamberGrading (quaternionicFirstEndChamber s (galleryChamber i.castSucc)) j =
            if ((galleryChamber i.castSucc).1 j).val = 0 then
              -quaternionicChamberGrading (galleryChamber i.castSucc) j
            else quaternionicChamberGrading (galleryChamber i.castSucc) j := by
        simp only [quaternionicFirstEndChamber, quaternionicChamberGrading]
        split_ifs <;> simp only [Units.val_neg, Int.cast_neg, neg_mul]
      have hgrades (j : Fin s) : quaternionicChamberGrading (galleryChamber i.succ) j =
          quaternionicChamberGrading (quaternionicFirstEndChamber s (galleryChamber i.castSucc)) j := by
        rw [hend]
        by_cases hj : j = wallU
        · subst j
          rw [hfirst]
          exact hflip
        · have hp : ((galleryChamber i.castSucc).1 j).val ≠ 0 := by
            intro h
            apply hj
            exact (galleryChamber i.castSucc).1.injective ((Fin.ext h).trans hfirst.symm)
          rw [if_neg hp]
          exact (hWallGradeStable j (hnonzero j hj)
            (congrArg (fun π : Equiv.Perm (Fin s) ↦ π j) hpositions)).symm
      refine ⟨hfirst, hmove, hunit, hChamberOrderUnique _ _ ?_⟩
      intro p q
      rw [funext hgrades]
    have hEndOriginalData (hEnd : wallU = wallV) :
        quaternionicChamberDegrees (galleryChamber i.castSucc) lam 0 = lam wallU ∧
          quaternionicChamberExponents (galleryChamber i.castSucc) (F.exponentsAt t.val) 0 =
            F.exponentsAt t.val wallU := by
      obtain ⟨hfirst, _, hunit, _⟩ := hEndChamberIdentity hEnd
      have hinv : (galleryChamber i.castSucc).1.symm 0 = wallU := by
        apply (galleryChamber i.castSucc).1.injective
        rw [Equiv.apply_symm_apply, hfirst]
      constructor <;> simp only [quaternionicChamberDegrees, quaternionicChamberExponents,
        hinv, hunit, Units.val_one, Int.cast_one, one_mul]
    have hEndActualScalar (hEnd : wallU = wallV) :
        let k := quaternionicChamberDegrees (galleryChamber i.castSucc) lam 0
        let v := quaternionicChamberExponents (galleryChamber i.castSucc) (F.exponentsAt t.val) 0
        let κ : ℝ := if k = 0 then (m : ℝ) + 3 / 2 else (m : ℝ)
        ((κ : ℂ) - v) / (κ + v) ≠ 0 := by
      dsimp only
      rw [(hEndOriginalData hEnd).1, (hEndOriginalData hEnd).2]
      exact hEndScalar (hEndChamberIdentity hEnd).2.1
    have hEndAdjacentLocality (hEnd : wallU = wallV) :
        (quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val
          (galleryChamber i.castSucc) (quaternionicFirstEndInclusion s m hs)).ker ≤
        ((quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val
          (galleryChamber i.succ) (quaternionicFirstEndInclusion s m hs)).comp
          (GKModule.linearMap (KS.operator t.val (galleryChamber i.castSucc)
            (galleryChamber i.succ) (hGalleryStepRegular i)))).ker := by
      have he := (hEndChamberIdentity hEnd).2.2.2
      generalize hGalleryStepRegular i = hreg
      revert hreg
      rw [he]
      exact hKSlocality.2 hs t.val (galleryChamber i.castSucc)
    have hNormalizedAtUnit {l : Type} [LieRing l] [LieAlgebra ℂ l] (L : l →ₗ⁅ℂ⁆ g)
        (hloc : (quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val
          (galleryChamber i.castSucc) L).ker ≤
          ((quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val
            (galleryChamber i.succ) L).comp (GKModule.linearMap (KS.operator t.val
              (galleryChamber i.castSucc) (galleryChamber i.succ) (hGalleryStepRegular i)))).ker)
        (v : Fin δ.dim → ℂ) :
        let a := galleryChamber i.castSucc
        let b := galleryChamber i.succ
        let R := quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a L
        let J := quaternionicChamberRestrictionOperator s m lam F.exponentsAt t.val a b
          (KS.operator t.val a b (hGalleryStepRegular i)) L hloc
        ((normalizingScalar⁻¹ • J) (R.rangeRestrict (lowestMap v))).val 1 =
          quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a
            (lowestMap ((pointRepresentation δ.action)
              (chamberCompactReordering a * (chamberCompactReordering b)⁻¹) v)) := by
      intro a b R J
      let k := chamberCompactReordering b
      let p := pointRepresentation δ.action
      let u := p k⁻¹ v
      have hu : p k u = v :=
        LinearMap.congr_fun ((p.map_mul k k⁻¹).symm.trans
          ((congrArg p (mul_inv_cancel k)).trans p.map_one)) v
      have ha : p (chamberCompactReordering a) u = p (chamberCompactReordering a * k⁻¹) v := by
        rw [map_mul]
        rfl
      let E := quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a
      let D := fun w : Fin δ.dim → ℂ ↦ ((normalizingScalar⁻¹ • J) (R.rangeRestrict (lowestMap w))).val 1
      have h := hLocalLowestNormalizedEvaluation L a b (hGalleryStepRegular i) hloc
        normalizingScalar hLowestNormalized lowestMap u
      exact (congrArg D hu.symm).trans (h.trans (congrArg (fun w ↦ E (lowestMap w)) ha))
    have hEndLowestAtUnit (hEnd : wallU = wallV) (v : Fin δ.dim → ℂ) :
        let R := quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val
          (galleryChamber i.castSucc) (quaternionicFirstEndInclusion s m hs)
        let J := quaternionicChamberRestrictionOperator s m lam F.exponentsAt t.val
          (galleryChamber i.castSucc) (galleryChamber i.succ)
          (KS.operator t.val (galleryChamber i.castSucc) (galleryChamber i.succ)
            (hGalleryStepRegular i)) (quaternionicFirstEndInclusion s m hs) (hEndAdjacentLocality hEnd)
        ((normalizingScalar⁻¹ • J)
          ⟨R (lowestMap v), R.mem_range_self (lowestMap v)⟩).val 1 =
            quaternionicChamberEvaluation s m lam (F.exponentsAt t.val)
              (galleryChamber i.castSucc) (lowestMap v) := by
      have hb : chamberCompactReordering (galleryChamber i.succ) =
          chamberCompactReordering (galleryChamber i.castSucc) := by
        rw [(hEndChamberIdentity hEnd).2.2.2, hFirstEndCompactReordering]
      have hv : (pointRepresentation δ.action) (chamberCompactReordering (galleryChamber i.castSucc) *
          (chamberCompactReordering (galleryChamber i.succ))⁻¹) v = v := by
        rw [hb, mul_inv_cancel]
        exact LinearMap.congr_fun (pointRepresentation δ.action).map_one v
      exact (hNormalizedAtUnit (quaternionicFirstEndInclusion s m hs) (hEndAdjacentLocality hEnd) v).trans
        (congrArg (fun w ↦ quaternionicChamberEvaluation s m lam (F.exponentsAt t.val)
          (galleryChamber i.castSucc) (lowestMap w)) hv)
    have hEndLowestSpansPositiveCoefficients
        (z : (chamberFamily t.val (galleryChamber i.castSucc)).V)
        (hz : ∀ X, (chamberFamily t.val (galleryChamber i.castSucc)).action
          (quaternionicFirstEndInclusion s m hs (endPositiveCompactInclusion X)) z = 0) :
        ∃ v : Fin δ.dim → ℂ,
          quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val
            (galleryChamber i.castSucc) (quaternionicFirstEndInclusion s m hs) z =
          quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val
            (galleryChamber i.castSucc) (quaternionicFirstEndInclusion s m hs) (lowestMap v) := by
      obtain ⟨v, hv⟩ := hLowestAtUnitSurjective
        (quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) (galleryChamber i.castSucc) z)
      exact ⟨v, hEndPositiveCoefficientUnique (galleryChamber i.castSucc) z (lowestMap v)
        hz (fun X ↦ hEndLowestPositiveAction (galleryChamber i.castSucc) lowestMap X v) hv.symm⟩
    have hEndPositiveKernelEvaluationZero (hEnd : wallU = wallV)
        (z : (chamberFamily t.val (galleryChamber i.castSucc)).V)
        (hz : ∀ X, (chamberFamily t.val (galleryChamber i.castSucc)).action
          (quaternionicFirstEndInclusion s m hs (endPositiveCompactInclusion X)) z = 0)
        (hA : GKModule.linearMap (normalizingScalar⁻¹ • KS.operator t.val
          (galleryChamber i.castSucc) (galleryChamber i.succ) (hGalleryStepRegular i)) z = 0) :
        quaternionicChamberEvaluation s m lam (F.exponentsAt t.val)
          (galleryChamber i.castSucc) z = 0 := by
      let a := galleryChamber i.castSucc
      let b := galleryChamber i.succ
      let j := quaternionicFirstEndInclusion s m hs
      let R := quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a j
      let J := quaternionicChamberRestrictionOperator s m lam F.exponentsAt t.val a b
        (KS.operator t.val a b (hGalleryStepRegular i)) j (hEndAdjacentLocality hEnd)
      obtain ⟨v, hv⟩ := hEndLowestSpansPositiveCoefficients z hz
      have hr : R.rangeRestrict z = R.rangeRestrict (lowestMap v) := Subtype.ext hv
      have hz' := hNormalizedRestrictionKernel j (hEndAdjacentLocality hEnd) z hA
      have hunit := (hCoefficientOne j a z).symm.trans
        ((LinearMap.congr_fun hv 1).trans (hCoefficientOne j a (lowestMap v)))
      exact hunit.trans ((hEndLowestAtUnit hEnd v).symm.trans
        ((congrArg (fun w : R.range ↦ ((normalizingScalar⁻¹ • J) w).val 1) hr.symm).trans
          hz'))
    have hEndKernelContractionEvaluationZero (hEnd : wallU = wallV)
        (w : Fin 1 ⊕ Fin 1 → ℂ)
        (f : endPositiveDefining →ₗ[ℂ] (chamberFamily t.val (galleryChamber i.castSucc)).V)
        (hf : ∀ X u, f (minusculeDefiningLieHom X u) =
          (chamberFamily t.val (galleryChamber i.castSucc)).action
            (quaternionicFirstEndInclusion s m hs (endPositiveCompactInclusion X)) (f u))
        (hA : ∀ u, GKModule.linearMap (normalizingScalar⁻¹ • KS.operator t.val
          (galleryChamber i.castSucc) (galleryChamber i.succ) (hGalleryStepRegular i)) (f u) = 0) :
        quaternionicChamberEvaluation s m lam (F.exponentsAt t.val)
          (galleryChamber i.castSucc)
            (endPositiveContraction (galleryChamber i.castSucc) w f endPositiveSymplecticTensor) = 0 := by
      let a := galleryChamber i.castSucc
      let C := endPositiveContraction a w f
      let j := quaternionicFirstEndInclusion s m hs
      let R := (chamberFamily t.val a).action.comp j
      let A := normalizingScalar⁻¹ • KS.operator t.val a (galleryChamber i.succ) (hGalleryStepRegular i)
      have hcompact (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
          (z : endPositiveDefining ⊗[ℂ] endPositiveDefining) :
          R (endPositiveCompactInclusion X) (C z) =
            C (TensorProduct.map (minusculeDefiningLieHom X) LinearMap.id z +
              TensorProduct.map LinearMap.id (minusculeDefiningLieHom X) z) := by
        induction z using TensorProduct.induction_on with
        | zero => simp only [map_zero, add_zero]
        | add z z' hz hz' =>
          simp only [map_add, hz, hz']
          abel
        | tmul v u =>
          change R (endPositiveCompactInclusion X)
              (endPositiveContraction a w f (v ⊗ₜ[ℂ] u)) =
            endPositiveContraction a w f
              (TensorProduct.map (minusculeDefiningLieHom X) LinearMap.id (v ⊗ₜ[ℂ] u) +
                TensorProduct.map LinearMap.id (minusculeDefiningLieHom X) (v ⊗ₜ[ℂ] u))
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, map_add,
            hEndPositiveContraction_tmul]
          change R (endPositiveCompactInclusion X) (R (endNoncompactSlice w v) (f u)) =
            R (endNoncompactSlice w (minusculeDefiningLieHom X v)) (f u) +
              R (endNoncompactSlice w v) (f (minusculeDefiningLieHom X u))
          have h := congrArg (fun T : Module.End ℂ (chamberFamily t.val a).V ↦ T (f u))
            (R.map_lie (endPositiveCompactInclusion X) (endNoncompactSlice w v))
          change R ⁅endPositiveCompactInclusion X, endNoncompactSlice w v⁆ (f u) =
            R (endPositiveCompactInclusion X) (R (endNoncompactSlice w v) (f u)) -
              R (endNoncompactSlice w v) (R (endPositiveCompactInclusion X) (f u)) at h
          have hb := congrArg (fun Y ↦ R Y (f u)) (hEndNoncompactPositiveBracket X v w)
          have he : f (minusculeDefiningLieHom X u) = R (endPositiveCompactInclusion X) (f u) := hf X u
          exact (sub_eq_iff_eq_add.mp (h.symm.trans hb)).trans
            (congrArg (fun y ↦ R (endNoncompactSlice w (minusculeDefiningLieHom X v)) (f u) +
              R (endNoncompactSlice w v) y) he.symm)
      have hkernel (z : endPositiveDefining ⊗[ℂ] endPositiveDefining) :
          GKModule.linearMap A (C z) = 0 := by
        induction z using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add z z' hz hz' => simp only [map_add, hz, hz', add_zero]
        | tmul v u =>
          change GKModule.linearMap A (endPositiveContraction a w f (v ⊗ₜ[ℂ] u)) = 0
          exact (congrArg (GKModule.linearMap A) (hEndPositiveContraction_tmul a w f v u)).trans
            (hNormalizedKernelStable (j (endNoncompactSlice w v)) (f u) (hA u))
      apply hEndPositiveKernelEvaluationZero hEnd (C endPositiveSymplecticTensor) _
        (hkernel endPositiveSymplecticTensor)
      intro X
      change R (endPositiveCompactInclusion X) (C endPositiveSymplecticTensor) = 0
      exact (hcompact X endPositiveSymplecticTensor).trans
        ((congrArg C (hEndPositiveSymplecticTensor_fixed X)).trans C.map_zero)
    have hEndKernelPositiveEvaluationZero (hEnd : wallU = wallV)
        (v : Fin τ.dim → ℂ)
        (hv : ∀ X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ,
          TauCeti.Comodule.coactComponent
            (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1)) (quaternionicFirstEndCompactTangent n m
              ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm (X, 0)))) v = 0) :
        quaternionicChamberEvaluation s m lam (F.exponentsAt t.val)
          (galleryChamber i.castSucc) (kernelMap v) = 0 := by
      apply hEndPositiveKernelEvaluationZero hEnd (kernelMap v) _ (hNormalizedKernelPoint v)
      intro X
      have he := quaternionicFirstEndCompactMap_intertwines n m
        (chamberFamily t.val (galleryChamber i.castSucc)) kernelMap
          ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm (X, 0)) v
      change (chamberFamily t.val (galleryChamber i.castSucc)).action
          (quaternionicFirstEndInclusion s m hs (endPositiveCompactInclusion X)) (kernelMap v) =
        kernelMap (TauCeti.Comodule.coactComponent
          (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1)) (quaternionicFirstEndCompactTangent n m
            ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm (X, 0)))) v) at he
      rw [hv, map_zero] at he
      exact he
    have hEndKernelPositiveTensorZero (hEnd : wallU = wallV)
        (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ))
        (hw : ∀ X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ,
          detectingTensorAction
            (endTensorLocalHom (galleryChamber i.castSucc) (X, 0)) w = 0) :
        endTensorFrobeniusMap (galleryChamber i.castSucc) kernelMap w = 0 := by
      have hfixed (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ) :
          TauCeti.Comodule.coactComponent
            (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1)) (quaternionicFirstEndCompactTangent n m
              ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm (X, 0))))
            (chamberUntwistedTensorVector (galleryChamber i.castSucc) w) = 0 := by
        rw [hEndChamberVectorPositiveAction, hw, map_zero]
      rw [hEndTensorOriginalEvaluation,
        hEndKernelPositiveEvaluationZero hEnd _ hfixed, map_zero]
    have hEndInducingSmall (hEnd : wallU = wallV) :
        quaternionicChamberDegrees (galleryChamber i.castSucc) lam 0 ≤ 1 := by
      rw [(hEndOriginalData hEnd).1]
      exact F.moving_degree wallU (hEndChamberIdentity hEnd).2.1
    have hEndInducingMinus (hEnd : wallU = wallV)
        (hk : quaternionicChamberDegrees (galleryChamber i.castSucc) lam 0 = 1) :
        minusculeShiftDegree σ = -1 := by
      exact hMovingOneNegative (hEndChamberIdentity hEnd).2.1
        ((hEndOriginalData hEnd).1.symm.trans hk)
    have hExchangeChamberIdentity (hExchange : wallU ≠ wallV) :
        ∃ e : Fin 2 ↪ Fin s, (e 0).val = (e 1).val + 1 ∧
          galleryChamber i.succ = quaternionicExchangeChamber s e (galleryChamber i.castSucc) ∧
          (((galleryChamber i.castSucc).1.symm (e 0) = wallU ∧
              (galleryChamber i.castSucc).1.symm (e 1) = wallV) ∨
            ((galleryChamber i.castSucc).1.symm (e 0) = wallV ∧
              (galleryChamber i.castSucc).1.symm (e 1) = wallU)) ∧
          quaternionicChamberExponents (galleryChamber i.castSucc) (F.exponentsAt t.val) (e 0) -
              quaternionicChamberExponents (galleryChamber i.castSucc) (F.exponentsAt t.val) (e 1) =
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt t.val) wallQ -
              OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt t.val) wallP := by
      have hnonzero (j : Fin s) : galleryRow (galleryTimes i) j ≠ 0 :=
        fun h ↦ hExchange ((hWallBlocks.1 j).mp h).1
      have hp : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (galleryRow (galleryTimes i)) wallP ≠ 0 := by
        intro h
        have he : |galleryRow (galleryTimes i) wallU| = 0 :=
          (hSignedAbsoluteWeight (galleryRow (galleryTimes i)) wallP).symm.trans
            (by rw [h, abs_zero])
        exact hnonzero wallU (abs_eq_zero.mp he)
      have hpair : ∃ u v : Fin s, ((u = wallU ∧ v = wallV) ∨ (u = wallV ∧ v = wallU)) ∧
          (galleryChamber i.castSucc).1 u < (galleryChamber i.castSucc).1 v ∧
          (galleryChamber i.succ).1 v < (galleryChamber i.succ).1 u ∧
          quaternionicChamberExponents (galleryChamber i.castSucc) (F.exponentsAt t.val)
                ((galleryChamber i.castSucc).1 v) -
              quaternionicChamberExponents (galleryChamber i.castSucc) (F.exponentsAt t.val)
                ((galleryChamber i.castSucc).1 u) =
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt t.val) wallQ -
              OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt t.val) wallP := by
        rcases lt_or_gt_of_ne hp with hneg | hpos
        · have hnegQ : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
              (galleryRow (galleryTimes i)) wallQ < 0 := hWallCollision ▸ hneg
          have hP := hGalleryNegativeRefinement i wallP hneg
          have hQ := hGalleryNegativeRefinement i wallQ hnegQ
          have hleft : |galleryRow (gallerySamples i.castSucc) wallV| <
              |galleryRow (gallerySamples i.castSucc) wallU| := by
            rw [← hSignedAbsoluteWeight (galleryRow (gallerySamples i.castSucc)) wallQ,
              ← hSignedAbsoluteWeight (galleryRow (gallerySamples i.castSucc)) wallP,
              abs_of_neg hQ.1, abs_of_neg hP.1]
            exact neg_lt_neg hWallOrder
          have hright : |galleryRow (gallerySamples i.succ) wallU| <
              |galleryRow (gallerySamples i.succ) wallV| := by
            rw [← hSignedAbsoluteWeight (galleryRow (gallerySamples i.succ)) wallP,
              ← hSignedAbsoluteWeight (galleryRow (gallerySamples i.succ)) wallQ,
              abs_of_neg hP.2, abs_of_neg hQ.2]
            exact neg_lt_neg hWallRight
          have hPopp : 0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ)
              (galleryRow (gallerySamples i.castSucc)) (oppositeSignedSplitAxis wallP) := by
            rw [hSignedOppositeWeight]
            exact neg_pos.mpr hP.1
          have hQopp : 0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ)
              (galleryRow (gallerySamples i.castSucc)) (oppositeSignedSplitAxis wallQ) := by
            rw [hSignedOppositeWeight]
            exact neg_pos.mpr hQ.1
          have hparamP := hChamberPositiveAxisParameter (galleryChamber i.castSucc)
            (F.exponentsAt t.val) (oppositeSignedSplitAxis wallP)
            ((hSignedOrderPositiveAxis _ _ (hGalleryChamber i.castSucc) _).mpr hPopp)
          have hparamQ := hChamberPositiveAxisParameter (galleryChamber i.castSucc)
            (F.exponentsAt t.val) (oppositeSignedSplitAxis wallQ)
            ((hSignedOrderPositiveAxis _ _ (hGalleryChamber i.castSucc) _).mpr hQopp)
          simp only [hSignedOppositeAxis, hSignedOppositeWeight] at hparamP hparamQ
          refine ⟨wallV, wallU, Or.inr ⟨rfl, rfl⟩,
            (hGalleryPositionOrder i.castSucc wallV wallU).mpr hleft,
            (hGalleryPositionOrder i.succ wallU wallV).mpr hright, ?_⟩
          rw [hparamP, hparamQ]
          ring
        · have hposQ : 0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ)
              (galleryRow (galleryTimes i)) wallQ := hWallCollision ▸ hpos
          have hP := hGalleryPositiveRefinement i wallP hpos
          have hQ := hGalleryPositiveRefinement i wallQ hposQ
          have hleft : |galleryRow (gallerySamples i.castSucc) wallU| <
              |galleryRow (gallerySamples i.castSucc) wallV| := by
            rw [← hSignedAbsoluteWeight (galleryRow (gallerySamples i.castSucc)) wallP,
              ← hSignedAbsoluteWeight (galleryRow (gallerySamples i.castSucc)) wallQ,
              abs_of_pos hP.1, abs_of_pos hQ.1]
            exact hWallOrder
          have hright : |galleryRow (gallerySamples i.succ) wallV| <
              |galleryRow (gallerySamples i.succ) wallU| := by
            rw [← hSignedAbsoluteWeight (galleryRow (gallerySamples i.succ)) wallQ,
              ← hSignedAbsoluteWeight (galleryRow (gallerySamples i.succ)) wallP,
              abs_of_pos hQ.2, abs_of_pos hP.2]
            exact hWallRight
          have hparamP := hChamberPositiveAxisParameter (galleryChamber i.castSucc)
            (F.exponentsAt t.val) wallP
            ((hSignedOrderPositiveAxis _ _ (hGalleryChamber i.castSucc) wallP).mpr hP.1)
          have hparamQ := hChamberPositiveAxisParameter (galleryChamber i.castSucc)
            (F.exponentsAt t.val) wallQ
            ((hSignedOrderPositiveAxis _ _ (hGalleryChamber i.castSucc) wallQ).mpr hQ.1)
          refine ⟨wallU, wallV, Or.inl ⟨rfl, rfl⟩,
            (hGalleryPositionOrder i.castSucc wallU wallV).mpr hleft,
            (hGalleryPositionOrder i.succ wallV wallU).mpr hright, ?_⟩
          rw [hparamQ, hparamP]
      obtain ⟨u, v, hsupport, huv, hvu, hparameter⟩ := hpair
      have hother (j k : Fin s) (h : (j ≠ u ∧ j ≠ v) ∨ (k ≠ u ∧ k ≠ v)) :
          (galleryChamber i.castSucc).1 j < (galleryChamber i.castSucc).1 k ↔
            (galleryChamber i.succ).1 j < (galleryChamber i.succ).1 k := by
        apply hOtherPositions j k
        rcases hsupport with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h
        · rcases h with ⟨hjv, hju⟩ | ⟨hkv, hku⟩
          · exact Or.inl ⟨hju, hjv⟩
          · exact Or.inr ⟨hku, hkv⟩
      obtain ⟨hadj, hpositions⟩ := hPermutationSingleSwap
        (galleryChamber i.castSucc).1 (galleryChamber i.succ).1 u v huv hvu hother
      have hne : (galleryChamber i.castSucc).1 v ≠ (galleryChamber i.castSucc).1 u := ne_of_gt huv
      let e : Fin 2 ↪ Fin s := ⟨![(galleryChamber i.castSucc).1 v, (galleryChamber i.castSucc).1 u], by
        intro j k h
        fin_cases j <;> fin_cases k
        · rfl
        · exact False.elim (hne h)
        · exact False.elim (hne h.symm)
        · rfl⟩
      have hcandidate : (galleryChamber i.succ).1 =
          (quaternionicExchangeChamber s e (galleryChamber i.castSucc)).1 := by
        change (galleryChamber i.succ).1 = (galleryChamber i.castSucc).1.trans
          (Equiv.swap ((galleryChamber i.castSucc).1 v) ((galleryChamber i.castSucc).1 u))
        rw [Equiv.swap_comm]
        exact hpositions
      have hgrades (j : Fin s) : quaternionicChamberGrading (galleryChamber i.succ) j =
          quaternionicChamberGrading (quaternionicExchangeChamber s e (galleryChamber i.castSucc)) j := by
        apply hRealAbsSignEq
        · rw [hChamberGradeAbs, hChamberGradeAbs, hcandidate]
        · exact (hWallSignStable j (hnonzero j)).symm.trans
            (hChamberExchangeSigns (galleryChamber i.castSucc) e j).symm
      have he : galleryChamber i.succ = quaternionicExchangeChamber s e (galleryChamber i.castSucc) := by
        apply hChamberOrderUnique
        intro p q
        rw [funext hgrades]
      have hinv₀ : (galleryChamber i.castSucc).1.symm (e 0) = v :=
        (galleryChamber i.castSucc).1.symm_apply_apply v
      have hinv₁ : (galleryChamber i.castSucc).1.symm (e 1) = u :=
        (galleryChamber i.castSucc).1.symm_apply_apply u
      refine ⟨e, hadj, he, ?_, hparameter⟩
      rcases hsupport with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inr ⟨hinv₀.trans hv, hinv₁.trans hu⟩
      · exact Or.inl ⟨hinv₀.trans hv, hinv₁.trans hu⟩
    have hExchangeAdjacentLocality (e : Fin 2 ↪ Fin s) (hadj : (e 0).val = (e 1).val + 1)
        (he : galleryChamber i.succ = quaternionicExchangeChamber s e (galleryChamber i.castSucc)) :
        (quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val
          (galleryChamber i.castSucc) (exchangeAmbientLieHom s m e)).ker ≤
        ((quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val
          (galleryChamber i.succ) (exchangeAmbientLieHom s m e)).comp
          (GKModule.linearMap (KS.operator t.val (galleryChamber i.castSucc)
            (galleryChamber i.succ) (hGalleryStepRegular i)))).ker := by
      generalize hGalleryStepRegular i = hreg
      revert hreg
      rw [he]
      exact hKSlocality.1 t.val (galleryChamber i.castSucc) e hadj
    let exchangePlanePoint (e : Fin 2 ↪ Fin s) (R : Type) [CommRing R] :
        Matrix.symplecticGroup (Fin 2) R →* Matrix.symplecticGroup (Fin s) R :=
      (symplecticReindex (exchangePlaneIndexEquiv e)).toMonoidHom.comp
        (symplecticDirectSum.comp ((MonoidHom.id _).prod 1))
    have hMatrixReindexMap {I J R R' : Type} [Fintype I] [DecidableEq I]
        [Fintype J] [DecidableEq J] [CommRing R] [CommRing R']
        (p : I ≃ J) (M : Matrix I I R) (f : R → R') :
        (Matrix.reindexAlgEquiv R R p M).map f =
          Matrix.reindexAlgEquiv R' R' p (M.map f) := rfl
    let planeCoordinate := ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 2
    let planeUniversal : Matrix.symplecticGroup (Fin 2) planeCoordinate :=
      ⟨Langlands.ClassicalAndExceptionalGroups.toSymplecticBlocks 2 planeCoordinate (quaternionicCompactUniversal 2).val,
        quaternionicCompactUniversal_symplectic 2⟩
    let planeCoordinateRestriction (e : Fin 2 ↪ Fin s) :=
      quaternionicCompactComplexEval s (exchangePlanePoint e planeCoordinate planeUniversal)
    have hPlaneCoordinateMatrix (e : Fin 2 ↪ Fin s) :
        Langlands.ClassicalAndExceptionalGroups.toSymplecticBlocks s planeCoordinate
          ((quaternionicCompactUniversal s).val.map (planeCoordinateRestriction e)) =
          (exchangePlanePoint e planeCoordinate planeUniversal).val :=
      quaternionicCompactComplexEval_matrix s _
    have hPlaneCoordinatePoint (e : Fin 2 ↪ Fin s) (p : planeCoordinate →ₐ[ℂ] ℂ) :
        p.comp (planeCoordinateRestriction e) =
          quaternionicCompactComplexEval s (exchangePlanePoint e ℂ
            (quaternionicCompactSymplecticPointHom 2 (WithConv.toConv p))) := by
      apply quaternionicCompactUpperCoordinate_ext s
      apply (Langlands.ClassicalAndExceptionalGroups.toSymplecticBlocks s ℂ).injective
      rw [quaternionicCompactComplexEval_matrix]
      have hp : planeUniversal.val.map p =
          (quaternionicCompactSymplecticPointHom 2 (WithConv.toConv p)).val :=
        (quaternionicCompactSymplecticPointHom_matrix 2 (WithConv.toConv p)).symm
      change (Langlands.ClassicalAndExceptionalGroups.toSymplecticBlocks s planeCoordinate
        ((quaternionicCompactUniversal s).val.map (planeCoordinateRestriction e))).map p =
          (exchangePlanePoint e ℂ (quaternionicCompactSymplecticPointHom 2 (WithConv.toConv p))).val
      rw [hPlaneCoordinateMatrix]
      let C := ExchangePlaneComplement e
      let k := exchangePlaneIndexEquiv e
      change (Matrix.reindexAlgEquiv planeCoordinate planeCoordinate (Equiv.sumCongr k k)
        (Matrix.reindexAlgEquiv planeCoordinate planeCoordinate (Equiv.sumSumSumComm (Fin 2) C (Fin 2) C).symm
          (Matrix.fromBlocks planeUniversal.val 0 0 (1 : Matrix (C ⊕ C) (C ⊕ C) planeCoordinate)))).map p = _
      rw [hMatrixReindexMap, hMatrixReindexMap, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero p),
        Matrix.map_zero _ (map_zero p), Matrix.map_one _ (map_zero p) (map_one p), hp]
      rfl
    let planeRestriction (e : Fin 2 ↪ Fin s) :=
      bialgHomOfPointHom (quaternionicCompactAlgebraicPointsSeparate 2)
        (planeCoordinateRestriction e)
        ((quaternionicCompactSymplecticPointEquiv s).symm.toMonoidHom.comp
          ((exchangePlanePoint e ℂ).comp (quaternionicCompactSymplecticPointHom 2))) (by
          intro p
          change ((quaternionicCompactSymplecticPointEquiv s).symm
            (exchangePlanePoint e ℂ (quaternionicCompactSymplecticPointHom 2 p))).ofConv =
              p.ofConv.comp (planeCoordinateRestriction e)
          rw [quaternionicCompactSymplecticPointEquiv_symm]
          exact (hPlaneCoordinatePoint e p.ofConv).symm)
    have hPlaneRestrictionTangent (e : Fin 2 ↪ Fin s)
        (D : AlgebraicGroupLieAlgebra ℂ planeCoordinate) :
        quaternionicCompactDefiningLieEquiv s (coordinateTangentMap (planeRestriction e) D) =
          exchangePlaneLeviLieHom e (quaternionicCompactDefiningLieEquiv 2 D, 0) := by
      let ℓ := tangentFunctional planeCoordinate D
      have hℓ₀ : ℓ 0 = 0 := map_zero _
      have hℓ₁ : ℓ 1 = 0 := by
        change (Coalgebra.counit (R := ℂ)) (D.val 1) = 0
        rw [D.val.map_one_eq_zero, map_zero]
      let C := ExchangePlaneComplement e
      let k := exchangePlaneIndexEquiv e
      have hOne : (1 : Matrix (C ⊕ C) (C ⊕ C) planeCoordinate).map ℓ = 0 := by
        ext i j
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij, hℓ₀, hℓ₁]
      have hPlane : planeUniversal.val.map ℓ = (quaternionicCompactDefiningLieEquiv 2 D).val := by
        have h := quaternionicCompactDefiningMatrixLieHom_apply 2 D
        change (quaternionicCompactDefiningLieEquiv 2 D).val =
          Langlands.ClassicalAndExceptionalGroups.toSymplecticBlocks 2 ℂ ((quaternionicCompactUniversal 2).val.map ℓ) at h
        exact h.symm
      apply Subtype.ext
      change quaternionicCompactDefiningMatrixLieHom s (coordinateTangentMap (planeRestriction e) D) = _
      rw [quaternionicCompactDefiningMatrixLieHom_apply, coordinateTangentMap_functional]
      change (Langlands.ClassicalAndExceptionalGroups.toSymplecticBlocks s planeCoordinate
        ((quaternionicCompactUniversal s).val.map (planeCoordinateRestriction e))).map ℓ = _
      rw [hPlaneCoordinateMatrix]
      change (Matrix.reindexAlgEquiv planeCoordinate planeCoordinate (Equiv.sumCongr k k)
        (Matrix.reindexAlgEquiv planeCoordinate planeCoordinate (Equiv.sumSumSumComm (Fin 2) C (Fin 2) C).symm
          (Matrix.fromBlocks planeUniversal.val 0 0 (1 : Matrix (C ⊕ C) (C ⊕ C) planeCoordinate)))).map ℓ = _
      rw [hMatrixReindexMap, hMatrixReindexMap, Matrix.fromBlocks_map, Matrix.map_zero _ hℓ₀,
        Matrix.map_zero _ hℓ₀, hOne, hPlane]
      rfl
    have hLowestExchangePlaneStable (e : Fin 2 ↪ Fin s)
        (K : Submodule ℂ (Fin lowestNegativeType.dim → ℂ))
        (hK : ∀ (X : exchangeLie) u, u ∈ K →
          quaternionicCompactMatrixAction s lowestNegativeType.action
            (exchangePlaneLeviLieHom e (X, 0)) u ∈ K)
        (g : Matrix.symplecticGroup (Fin 2) ℂ) (u : Fin lowestNegativeType.dim → ℂ) (hu : u ∈ K) :
        lowestNegativeSymplectic (exchangePlanePoint e ℂ g) u ∈ K := by
      let f := planeRestriction e
      let c := corestrictRationalComodule f.toCoalgHom lowestNegativeType.action
      letI := c
      have hLie (D : AlgebraicGroupLieAlgebra ℂ planeCoordinate)
          (v : Fin lowestNegativeType.dim → ℂ) :
          lieAction (Fin lowestNegativeType.dim → ℂ) D v =
            quaternionicCompactMatrixAction s lowestNegativeType.action
              (exchangePlaneLeviLieHom e (quaternionicCompactDefiningLieEquiv 2 D, 0)) v := by
        have hD := congrArg (quaternionicCompactDefiningLieEquiv s).symm
          (hPlaneRestrictionTangent e D)
        rw [LieEquiv.symm_apply_apply] at hD
        change LinearMap.tensorComponent (tangentFunctional planeCoordinate D)
          (TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap (lowestNegativeType.action.coact v)) = _
        rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
        change LinearMap.tensorComponent
          ((tangentFunctional planeCoordinate D).comp f.toCoalgHom.toLinearMap)
            (lowestNegativeType.action.coact v) = _
        rw [← coordinateTangentMap_functional f D, hD]
        rfl
      have hStable (D : AlgebraicGroupLieAlgebra ℂ planeCoordinate)
          (v : Fin lowestNegativeType.dim → ℂ) (hv : v ∈ K) :
          lieAction (Fin lowestNegativeType.dim → ℂ) D v ∈ K := by
        rw [hLie]
        exact hK _ v hv
      let N := quaternionicCompactLieStableSubcomodule 2 K hStable
      let p := (quaternionicCompactSymplecticPointEquiv 2).symm g
      let v : N := ⟨u, hu⟩
      have hp : quaternionicCompactSymplecticPointHom 2 (WithConv.toConv p.ofConv) = g :=
        (quaternionicCompactSymplecticPointEquiv 2).apply_symm_apply g
      have hmem : atPoint p.ofConv c u ∈ K := by
        have h := atPoint_natural p.ofConv N.subtype.toLinearMap N.subtype.map_coact v
        exact h.symm ▸ (atPoint p.ofConv N.instComodule v).property
      rw [SectionFour.pairCoordinate_corestrict_atPoint f lowestNegativeType.action] at hmem
      change atPoint (p.ofConv.comp (planeCoordinateRestriction e)) lowestNegativeType.action u ∈ K at hmem
      rw [hPlaneCoordinatePoint, hp] at hmem
      simpa only [lowestNegativeSymplectic, quaternionicCompactSymplecticRepresentation_apply] using hmem
    have hExchangePlanePointSwap (e : Fin 2 ↪ Fin s) :
        exchangePlanePoint e ℂ
          (endQuaternionSymplecticHom 2 (endQuaternionPermutation (Equiv.swap (0 : Fin 2) 1))) =
        endQuaternionSymplecticHom s (endQuaternionPermutation (Equiv.swap (e 0) (e 1))) := by
      let C := ExchangePlaneComplement e
      let k := exchangePlaneIndexEquiv e
      let π := Equiv.swap (e 0) (e 1)
      let π₂ := Equiv.swap (0 : Fin 2) 1
      have hleft (i : Fin 2) : π.symm (k (.inl i)) = k (.inl (π₂.symm i)) := by
        fin_cases i <;> simp [π, π₂, k, exchangePlaneIndexEquiv_left]
      have hright (i : C) : π.symm (k (.inr i)) = k (.inr i) := by
        have h₀ : i.val ≠ e 0 := fun h ↦ i.property ⟨0, h.symm⟩
        have h₁ : i.val ≠ e 1 := fun h ↦ i.property ⟨1, h.symm⟩
        simp [π, k, exchangePlaneIndexEquiv_right, Equiv.swap_apply_def, h₀, h₁]
      have hpre (u : Fin 2 ⊕ Fin 2) :
          (Equiv.sumCongr π.symm π.symm)
              ((Equiv.sumCongr k k) ((Equiv.sumSumSumComm (Fin 2) C (Fin 2) C).symm (.inl u))) =
            (Equiv.sumCongr k k) ((Equiv.sumSumSumComm (Fin 2) C (Fin 2) C).symm
              (.inl ((Equiv.sumCongr π₂.symm π₂.symm) u))) := by
        cases u with
        | inl u => exact congrArg Sum.inl (hleft u)
        | inr u => exact congrArg Sum.inr (hleft u)
      have hpost (u : C ⊕ C) :
          (Equiv.sumCongr π.symm π.symm)
              ((Equiv.sumCongr k k) ((Equiv.sumSumSumComm (Fin 2) C (Fin 2) C).symm (.inr u))) =
            (Equiv.sumCongr k k) ((Equiv.sumSumSumComm (Fin 2) C (Fin 2) C).symm (.inr u)) := by
        cases u with
        | inl u => exact congrArg Sum.inl (hright u)
        | inr u => exact congrArg Sum.inr (hright u)
      let reindex := (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.sumSumSumComm (Fin 2) C (Fin 2) C).symm).trans
        (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.sumCongr k k))
      let Eidx := (Equiv.sumSumSumComm (Fin 2) C (Fin 2) C).symm.trans (Equiv.sumCongr k k)
      let P₂ := endQuaternionMatrix 2 (endQuaternionPermutation π₂)
      let P := endQuaternionMatrix s (endQuaternionPermutation π)
      apply Subtype.ext
      change reindex (Matrix.fromBlocks P₂ 0 0 (1 : Matrix (C ⊕ C) (C ⊕ C) ℂ)) = P
      have hEntry (i j : (Fin 2 ⊕ Fin 2) ⊕ (C ⊕ C)) :
          reindex.symm P i j = P (Eidx i) (Eidx j) := rfl
      have hEq : Matrix.fromBlocks P₂ 0 0 (1 : Matrix (C ⊕ C) (C ⊕ C) ℂ) = reindex.symm P := by
        ext (u | u) (v | v) <;> rw [hEntry] <;> dsimp only [P] <;> rw [hNativePermutationEntry π]
        · change P₂ u v = (Pi.single (Eidx (.inl v)) (1 : ℂ) : Fin s ⊕ Fin s → ℂ)
            ((Equiv.sumCongr π.symm π.symm) (Eidx (.inl u)))
          rw [show (Equiv.sumCongr π.symm π.symm) (Eidx (.inl u)) =
            Eidx (.inl ((Equiv.sumCongr π₂.symm π₂.symm) u)) from hpre u]
          dsimp only [P₂]
          rw [hNativePermutationEntry]
          simp only [Pi.single_apply, Eidx.injective.eq_iff, Sum.inl.injEq]
        · change (0 : ℂ) = (Pi.single (Eidx (.inr v)) (1 : ℂ) : Fin s ⊕ Fin s → ℂ)
            ((Equiv.sumCongr π.symm π.symm) (Eidx (.inl u)))
          rw [show (Equiv.sumCongr π.symm π.symm) (Eidx (.inl u)) =
            Eidx (.inl ((Equiv.sumCongr π₂.symm π₂.symm) u)) from hpre u]
          simp only [Pi.single_apply, Eidx.injective.eq_iff, Sum.inl_ne_inr, if_false]
        · change (0 : ℂ) = (Pi.single (Eidx (.inl v)) (1 : ℂ) : Fin s ⊕ Fin s → ℂ)
            ((Equiv.sumCongr π.symm π.symm) (Eidx (.inr u)))
          rw [show (Equiv.sumCongr π.symm π.symm) (Eidx (.inr u)) = Eidx (.inr u) from hpost u]
          simp only [Pi.single_apply, Eidx.injective.eq_iff, Sum.inr_ne_inl, if_false]
        · change (1 : Matrix (C ⊕ C) (C ⊕ C) ℂ) u v = (Pi.single (Eidx (.inr v)) (1 : ℂ) : Fin s ⊕ Fin s → ℂ)
            ((Equiv.sumCongr π.symm π.symm) (Eidx (.inr u)))
          rw [show (Equiv.sumCongr π.symm π.symm) (Eidx (.inr u)) = Eidx (.inr u) from hpost u]
          simp only [Pi.single_apply, Eidx.injective.eq_iff, Sum.inr.injEq, Matrix.one_apply]
      exact (congrArg reindex hEq).trans (reindex.apply_symm_apply P)
    have hExchangeLowestFrame (f : Fin 2 ↪ Fin s) :
        ∃ v₀ w : Fin lowestNegativeType.dim → ℂ,
          v₀ ≠ 0 ∧
          (∀ x y : ℂ, quaternionicCompactMatrixAction s lowestNegativeType.action
            (exchangePlaneLeviLieHom f (exchangeH x y, 0)) v₀ =
              ((max (lam (f 0)) (lam (f 1)) : ℕ) * (x : ℂ) +
                (min (lam (f 0)) (lam (f 1)) : ℕ) * (y : ℂ)) • v₀) ∧
          quaternionicCompactMatrixAction s lowestNegativeType.action
            (exchangePlaneLeviLieHom f (exchangeE 0, 0)) v₀ = 0 ∧
          quaternionicCompactMatrixAction s lowestNegativeType.action
            (exchangePlaneLeviLieHom f (exchangeE 1, 0)) v₀ = 0 ∧
          (∀ (K : Submodule ℂ (Fin lowestNegativeType.dim → ℂ)),
            (∀ (X : exchangeLie) z, z ∈ K →
              quaternionicCompactMatrixAction s lowestNegativeType.action
                (exchangePlaneLeviLieHom f (X, 0)) z ∈ K) → v₀ ∈ K → w ∈ K) ∧
          (∀ k : Fin s, quaternionicCompactMatrixAction s lowestNegativeType.action
            (minusculeDiagonal (Pi.single k (1 : ℂ))).val w = (lam k : ℂ) • w) ∧
          ∃ c : ℂ, c ≠ 0 ∧
            lowestUntwistedFrobenius (galleryChamber i.castSucc) lowestMap w =
              c • quaternionicResidualCoefficientHighest lam := by
      as_aux_lemma =>
        let σ : Equiv.Perm (Fin s) :=
          if f 1 < f 0 then Equiv.refl _ else Equiv.swap (f 0) (f 1)
        let b := f.trans σ.symm.toEmbedding
        have hne : f 0 ≠ f 1 := fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (f.injective h)
        have hor : b 1 < b 0 ∧ lam (b 1) = max (lam (f 0)) (lam (f 1)) ∧
            lam (b 0) = min (lam (f 0)) (lam (f 1)) := by
          by_cases h : f 1 < f 0
          · have hRowOrder := hlam h.le
            simpa [b, σ, h, max_eq_right hRowOrder, min_eq_left hRowOrder] using h
          · have h' : f 0 < f 1 := (lt_or_gt_of_ne hne).resolve_right h
            have hRowOrder := hlam h'.le
            simpa [b, σ, h, max_eq_left hRowOrder, min_eq_right hRowOrder] using h'
        let g₂ : Matrix.symplecticGroup (Fin 2) ℂ :=
          if f 1 < f 0 then 1 else
            endQuaternionSymplecticHom 2 (endQuaternionPermutation (Equiv.swap (0 : Fin 2) 1))
        have hPermOne : endQuaternionSymplecticHom s (endQuaternionPermutation (Equiv.refl (Fin s))) = 1 := by
          apply Subtype.ext
          ext j k
          change endQuaternionMatrix s (endQuaternionPermutation (Equiv.refl (Fin s))) j k = _
          rw [hNativePermutationEntry]
          cases j <;> simp [Pi.single_apply, Matrix.one_apply]
        have hg₂ : exchangePlanePoint f ℂ g₂ = endQuaternionSymplecticHom s (endQuaternionPermutation σ) := by
          by_cases h : f 1 < f 0
          · simp [g₂, σ, h, hPermOne]
          · simpa only [g₂, σ, if_neg h] using hExchangePlanePointSwap f
        obtain ⟨w, hw, hWeight, hCartan, hRoot₀, hRoot₁⟩ := hLowestNegativeExchangeHighest b hor.1
        let G := lowestNegativeSymplectic (exchangePlanePoint f ℂ g₂)
        let v₀ := G w
        have hG (X : exchangeLie) :
            quaternionicCompactMatrixAction s lowestNegativeType.action
              (exchangePlaneLeviLieHom f (X, 0)) v₀ =
              G (quaternionicCompactMatrixAction s lowestNegativeType.action
                (exchangePlaneLeviLieHom b (X, 0)) w) := by
          have h := hNativePermutationCovariance lowestNegativeType.action σ
            (exchangePlaneLeviLieHom b (X, 0)) w
          rw [hExchangePlaneLeviReindex σ f, ← hg₂] at h
          exact h
        have hInv : lowestNegativeSymplectic (exchangePlanePoint f ℂ g₂⁻¹) v₀ = w := by
          change (lowestNegativeSymplectic (exchangePlanePoint f ℂ g₂⁻¹) * G) w = w
          dsimp only [G]
          rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
          rfl
        have hv₀ : v₀ ≠ 0 := fun h ↦ hw (hInv.symm.trans
          ((congrArg (lowestNegativeSymplectic (exchangePlanePoint f ℂ g₂⁻¹)) h).trans (map_zero _)))
        refine ⟨v₀, w, hv₀, ?_, ?_, ?_, ?_, hWeight, ?_⟩
        · intro x y
          rw [hG, hCartan, map_smul, hor.2.1, hor.2.2]
        · rw [hG, hRoot₀, map_zero]
        · rw [hG, hRoot₁, map_zero]
        · intro K hK h
          rw [← hInv]
          exact hLowestExchangePlaneStable f K hK g₂⁻¹ v₀ h
        · exact hLowestUntwistedFrobeniusHighest _ lowestMap w hLowestMap hw hWeight
    have hExchangeRelativeReordering (a : QuaternionicOrdinaryChamber s) (e : Fin 2 ↪ Fin s) :
        let σ := Equiv.swap (e 0) (e 1)
        let P := endQuaternionSymplecticHom s (endQuaternionPermutation σ)
        chamberCompactReordering a * (chamberCompactReordering (quaternionicExchangeChamber s e a))⁻¹ =
          complexMatrixPoint (symplecticReindex (S := ℂ) finSumFinEquiv (symplecticDirectSum (P, 1)), P) := by
      intro σ P
      let Q (p : Equiv.Perm (Fin s)) := endQuaternionSymplecticHom s (endQuaternionPermutation p)
      let R (p : Equiv.Perm (Fin s)) := complexMatrixPoint
        (symplecticReindex (S := ℂ) finSumFinEquiv (symplecticDirectSum (Q p, 1)), Q p)
      have hQ (p q : Equiv.Perm (Fin s)) : Q (p.trans q) = Q q * Q p := by
        apply Subtype.ext
        have h (z : Fin s ⊕ Fin s → ℂ) (j : Fin s ⊕ Fin s) :
            (Q (p.trans q)).val.mulVec z j = (Q q).val.mulVec ((Q p).val.mulVec z) j := by
          change (endQuaternionMatrix s (endQuaternionPermutation (p.trans q))).mulVec z j =
            (endQuaternionMatrix s (endQuaternionPermutation q)).mulVec
              ((endQuaternionMatrix s (endQuaternionPermutation p)).mulVec z) j
          rw [hNativePermutationMatrix, hNativePermutationMatrix, hNativePermutationMatrix]
          cases j <;> rfl
        ext j k
        have hv := h (Pi.single k (1 : ℂ)) j
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hv
        exact hv
      have hR (p q : Equiv.Perm (Fin s)) : R (p.trans q) = R q * R p := by
        dsimp only [R]
        rw [← complexMatrixPoint.map_mul, hQ]
        change complexMatrixPoint
            (symplecticReindex (S := ℂ) finSumFinEquiv (symplecticDirectSum (Q q * Q p, 1)), Q q * Q p) =
          complexMatrixPoint
            (symplecticReindex (S := ℂ) finSumFinEquiv (symplecticDirectSum (Q q, 1)) *
              symplecticReindex (S := ℂ) finSumFinEquiv (symplecticDirectSum (Q p, 1)), Q q * Q p)
        have hpair : (Q q * Q p, (1 : Matrix.symplecticGroup (Fin m) ℂ)) =
            (Q q, 1) * (Q p, 1) := by simp
        rw [hpair, map_mul, map_mul]
      have hChamber (c : QuaternionicOrdinaryChamber s) : chamberCompactReordering c = R c.1 := by
        change WithConv.toConv (quaternionicCompactProductComplexEval (s + m) s
          (endQuaternionSymplecticHom (s + m) (chamberPositiveElement c)) (Q c.1)) = _
        rw [hChamberPositiveAssembly]
        exact (hComplexMatrixPoint _ _).symm
      rw [hChamber, hChamber]
      change R a.1 * (R (a.1.trans σ))⁻¹ = R σ
      have hcancel : R σ * R (a.1.trans σ) = R a.1 := by
        rw [← hR]
        congr 1
        apply Equiv.ext; intro j
        exact Equiv.swap_apply_self _ _ _
      calc
        _ = (R σ * R (a.1.trans σ)) * (R (a.1.trans σ))⁻¹ :=
          congrArg (fun q ↦ q * (R (a.1.trans σ))⁻¹) hcancel.symm
        _ = R σ := by rw [mul_assoc, mul_inv_cancel, mul_one]
    have hExchangeLowestAtUnit (e : Fin 2 ↪ Fin s) (hadj : (e 0).val = (e 1).val + 1)
        (he : galleryChamber i.succ = quaternionicExchangeChamber s e (galleryChamber i.castSucc))
        (v : Fin δ.dim → ℂ) :
        let a := galleryChamber i.castSucc
        let b := galleryChamber i.succ
        let L := exchangeAmbientLieHom s m e
        let R := quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a L
        let J := quaternionicChamberRestrictionOperator s m lam F.exponentsAt t.val a b
          (KS.operator t.val a b (hGalleryStepRegular i)) L (hExchangeAdjacentLocality e hadj he)
        ((normalizingScalar⁻¹ • J)
          ⟨R (lowestMap v), R.mem_range_self (lowestMap v)⟩).val 1 =
            quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a
              (lowestMap ((pointRepresentation δ.action)
                (chamberCompactReordering a * (chamberCompactReordering b)⁻¹) v)) := by
      exact hNormalizedAtUnit (exchangeAmbientLieHom s m e) (hExchangeAdjacentLocality e hadj he) v
    have hExchangeLowestRangeReordering
        {V : Type} [AddCommGroup V] [Module ℂ V]
        (e : Fin 2 ↪ Fin s)
        (he : galleryChamber i.succ = quaternionicExchangeChamber s e (galleryChamber i.castSucc))
        (ρ : exchangeLie →ₗ⁅ℂ⁆ Module.End ℂ V)
        (j : V →ₗ[ℂ] (Fin δ.dim → ℂ))
        (hj : ∀ X v, lowestMap (j (ρ X v)) = (chamberFamily t.val (galleryChamber i.castSucc)).action
          (exchangeAmbientLieHom s m e X.val) (lowestMap (j v))) :
        ∀ v, ∃ w, (pointRepresentation δ.action)
          (chamberCompactReordering (galleryChamber i.castSucc) *
            (chamberCompactReordering (galleryChamber i.succ))⁻¹) (j w) = j v := by
      let a := galleryChamber i.castSucc
      let κ := chamberCompactReordering a * (chamberCompactReordering (galleryChamber i.succ))⁻¹
      let g₂ := endQuaternionSymplecticHom 2 (endQuaternionPermutation (Equiv.swap (0 : Fin 2) 1))
      let P := endQuaternionSymplecticHom s (endQuaternionPermutation (Equiv.swap (e 0) (e 1)))
      let Q := lowestNegativeSymplectic lowestNegativeQuarterTurn
      let F₀ := Q.comp (lowestNegativeCoordinates.toLinearMap.comp j)
      have hLowestInj : Function.Injective lowestMap :=
        simple_hom_injective δ.action (chamberFamily t.val a).coaction δ.simple.2 lowestMap
          (fun h ↦ hLowestMap (by ext v; exact LinearMap.congr_fun h v))
      have hStable (X : exchangeLie) z (hz : z ∈ F₀.range) :
          quaternionicCompactMatrixAction s lowestNegativeType.action
            (exchangePlaneLeviLieHom e (X, 0)) z ∈ F₀.range := by
        obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hz
        refine LinearMap.mem_range.mpr ⟨ρ X v, ?_⟩
        let D := exchangeAmbientCompactTangent s m e X
        let Y := exchangePlaneLeviLieHom e (X, 0)
        have hD : (quaternionicCompactProductDefiningLieEquiv (s + m) s D).2 =
            exchangeSignLieEquiv (Fin s) Y := by
          change ((quaternionicCompactProductDefiningLieEquiv (s + m) s)
            ((quaternionicCompactProductDefiningLieEquiv (s + m) s).symm
              (quaternionicCompactLinePositiveHom s m Y, exchangeSignLieEquiv (Fin s) Y))).2 = _
          rw [LieEquiv.apply_symm_apply]
        have hjD : j (ρ X v) =
            TauCeti.Comodule.coactComponent (tangentFunctional globalCoordinates D) (j v) :=
          hLowestInj ((hj X v).trans
            (exchangeAmbientCompactMap_intertwines s m e (chamberFamily t.val a) lowestMap X (j v)))
        have hNeg := hLowestNegativeDifferential D (j v)
        rw [← hjD, hD] at hNeg
        change Q (lowestNegativeCoordinates (j (ρ X v))) =
          quaternionicCompactMatrixAction s lowestNegativeType.action Y
            (Q (lowestNegativeCoordinates (j v)))
        exact (congrArg Q hNeg).trans
          (hQuarterTurnCompactCovariance lowestNegativeType.action Y (lowestNegativeCoordinates (j v))).symm
      have hQP : lowestNegativeQuarterTurn * P = P * lowestNegativeQuarterTurn := by
        apply Subtype.ext
        change (Complex.I • symplecticSignMatrix (Fin s) ℂ) * P.val =
          P.val * (Complex.I • symplecticSignMatrix (Fin s) ℂ)
        rw [Matrix.smul_mul, Matrix.mul_smul]
        exact congrArg (fun A ↦ Complex.I • A) (hNativePermutationSignMatrix (Equiv.swap (e 0) (e 1))).symm
      have hTransport (v : Fin δ.dim → ℂ) :
          Q (lowestNegativeCoordinates ((pointRepresentation δ.action) κ v)) =
            lowestNegativeSymplectic P (Q (lowestNegativeCoordinates v)) := by
        have hκ : κ = complexMatrixPoint
            (symplecticReindex (S := ℂ) finSumFinEquiv (symplecticDirectSum (P, 1)), P) := by
          change chamberCompactReordering a * (chamberCompactReordering (galleryChamber i.succ))⁻¹ = _
          rw [he]
          exact hExchangeRelativeReordering a e
        rw [hκ, hLowestNegativeSymplecticCoordinates]
        change (lowestNegativeSymplectic lowestNegativeQuarterTurn * lowestNegativeSymplectic P)
            (lowestNegativeCoordinates v) =
          (lowestNegativeSymplectic P * lowestNegativeSymplectic lowestNegativeQuarterTurn)
            (lowestNegativeCoordinates v)
        rw [← map_mul, ← map_mul, hQP]
      have hQInj : Function.Injective Q := by
        intro u v huv
        have h := congrArg (lowestNegativeSymplectic lowestNegativeQuarterTurn⁻¹) huv
        change (lowestNegativeSymplectic lowestNegativeQuarterTurn⁻¹ * Q) u =
          (lowestNegativeSymplectic lowestNegativeQuarterTurn⁻¹ * Q) v at h
        dsimp only [Q] at h
        rw [← map_mul, inv_mul_cancel, map_one] at h
        exact h
      intro v
      have hmem := hLowestExchangePlaneStable e F₀.range hStable g₂⁻¹ (F₀ v) (F₀.mem_range_self v)
      have hp : exchangePlanePoint e ℂ g₂ = P := hExchangePlanePointSwap e
      rw [map_inv, hp] at hmem
      obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hmem
      refine ⟨w, lowestNegativeCoordinates.injective (hQInj ?_)⟩
      change Q (lowestNegativeCoordinates ((pointRepresentation δ.action) κ (j w))) =
        Q (lowestNegativeCoordinates (j v))
      rw [hTransport]
      change lowestNegativeSymplectic P (F₀ w) = F₀ v
      rw [hw]
      exact LinearMap.congr_fun ((lowestNegativeSymplectic.map_mul P P⁻¹).symm.trans
        ((congrArg lowestNegativeSymplectic (mul_inv_cancel P)).trans lowestNegativeSymplectic.map_one)) (F₀ v)
    have hExchangeKernelEvaluationOnLowest
        {V : Type} [AddCommGroup V] [Module ℂ V]
        (e : Fin 2 ↪ Fin s) (hadj : (e 0).val = (e 1).val + 1)
        (he : galleryChamber i.succ = quaternionicExchangeChamber s e (galleryChamber i.castSucc))
        (ρ : exchangeLie →ₗ⁅ℂ⁆ Module.End ℂ V)
        (f : V →ₗ[ℂ] (chamberFamily t.val (galleryChamber i.castSucc)).V)
        (j : V →ₗ[ℂ] (Fin δ.dim → ℂ))
        (hf : ∀ X v, f (ρ X v) = (chamberFamily t.val (galleryChamber i.castSucc)).action
          (exchangeAmbientLieHom s m e X.val) (f v))
        (hj : ∀ X v, lowestMap (j (ρ X v)) = (chamberFamily t.val (galleryChamber i.castSucc)).action
          (exchangeAmbientLieHom s m e X.val) (lowestMap (j v)))
        (hEval : ∀ v, quaternionicChamberEvaluation s m lam (F.exponentsAt t.val)
            (galleryChamber i.castSucc) (f v) =
          quaternionicChamberEvaluation s m lam (F.exponentsAt t.val)
            (galleryChamber i.castSucc) (lowestMap (j v)))
        (hKer : ∀ v, GKModule.linearMap (normalizingScalar⁻¹ • KS.operator t.val
          (galleryChamber i.castSucc) (galleryChamber i.succ) (hGalleryStepRegular i)) (f v) = 0) :
        ∀ v, quaternionicChamberEvaluation s m lam (F.exponentsAt t.val)
          (galleryChamber i.castSucc) (f v) = 0 := by
      let a := galleryChamber i.castSucc
      let b := galleryChamber i.succ
      let L := exchangeAmbientLieHom s m e
      let R := quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a L
      let J := quaternionicChamberRestrictionOperator s m lam F.exponentsAt t.val a b
        (KS.operator t.val a b (hGalleryStepRegular i)) L (hExchangeAdjacentLocality e hadj he)
      have hRestriction (w : V) :
          (⟨R (f w), R.mem_range_self (f w)⟩ : R.range) =
            ⟨R (lowestMap (j w)), R.mem_range_self (lowestMap (j w))⟩ :=
        Subtype.ext (hExchangeCompactCoefficientUnique a e hadj ρ f (lowestMap.toLinearMap.comp j)
          hf hj hEval w)
      intro v
      obtain ⟨w, hw⟩ := hExchangeLowestRangeReordering e he ρ j hj v
      have hZero := hNormalizedRestrictionKernel L (hExchangeAdjacentLocality e hadj he)
        (f w) (hKer w)
      have hLowestZero := (congrArg (fun u : R.range ↦ ((normalizingScalar⁻¹ • J) u).val 1)
        (hRestriction w).symm).trans hZero
      let E := quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a
      exact (hEval v).trans ((congrArg (fun x ↦ E (lowestMap x)) hw.symm).trans
        ((hExchangeLowestAtUnit e hadj he (j w)).symm.trans hLowestZero))
    have hMovingOriginalPair (e : Fin 2 ↪ Fin s)
        (hsupport : (((galleryChamber i.castSucc).1.symm (e 0) = wallU ∧
            (galleryChamber i.castSucc).1.symm (e 1) = wallV) ∨
          ((galleryChamber i.castSucc).1.symm (e 0) = wallV ∧
            (galleryChamber i.castSucc).1.symm (e 1) = wallU))) :
        ∃ f : Fin 2 ↪ Fin s,
          (f = e.trans (galleryChamber i.castSucc).1.symm.toEmbedding ∨
            f = (Equiv.swap (0 : Fin 2) 1).toEmbedding.trans
              (e.trans (galleryChamber i.castSucc).1.symm.toEmbedding)) ∧
          f 0 ∈ F.moving ∧ ((f 0 = wallU ∧ f 1 = wallV) ∨ (f 0 = wallV ∧ f 1 = wallU)) := by
      let original := e.trans (galleryChamber i.castSucc).1.symm.toEmbedding
      have hs : (original 0 = wallU ∧ original 1 = wallV) ∨
          (original 0 = wallV ∧ original 1 = wallU) := hsupport
      have hm : original 0 ∈ F.moving ∨ original 1 ∈ F.moving := by
        rcases hs with h | h
        · simpa only [h.1, h.2] using hWallHasMovingLine
        · simpa only [h.1, h.2] using hWallHasMovingLine.elim Or.inr Or.inl
      by_cases hfirst : original 0 ∈ F.moving
      · exact ⟨original, Or.inl rfl, hfirst, hs⟩
      · refine ⟨(Equiv.swap (0 : Fin 2) 1).toEmbedding.trans original, Or.inr rfl,
          hm.resolve_left hfirst, ?_⟩
        change (original 1 = wallU ∧ original 0 = wallV) ∨
          (original 1 = wallV ∧ original 0 = wallU)
        rcases hs with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
        · exact Or.inr ⟨h₁, h₀⟩
        · exact Or.inl ⟨h₁, h₀⟩
    let exchangeOrderedPair (hExchange : wallU ≠ wallV) : Fin 2 ↪ Fin s :=
      (hExchangeChamberIdentity hExchange).choose
    let exchangeSmallPair (hExchange : wallU ≠ wallV) : Fin 2 ↪ Fin s :=
      (hMovingOriginalPair (exchangeOrderedPair hExchange)
        (hExchangeChamberIdentity hExchange).choose_spec.2.2.1).choose
    have hExchangeSmallMoving (hExchange : wallU ≠ wallV) : exchangeSmallPair hExchange 0 ∈ F.moving :=
      (hMovingOriginalPair (exchangeOrderedPair hExchange)
        (hExchangeChamberIdentity hExchange).choose_spec.2.2.1).choose_spec.2.1
    have hExchangeSmallSupport (hExchange : wallU ≠ wallV) :
        (exchangeSmallPair hExchange 0 = wallU ∧ exchangeSmallPair hExchange 1 = wallV) ∨
          (exchangeSmallPair hExchange 0 = wallV ∧ exchangeSmallPair hExchange 1 = wallU) :=
      (hMovingOriginalPair (exchangeOrderedPair hExchange)
        (hExchangeChamberIdentity hExchange).choose_spec.2.2.1).choose_spec.2.2
    let wallParameter := OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt t.val) wallQ -
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt t.val) wallP
    have hWallDetectedScalar (j k : Fin s) (hj : j ∈ F.moving)
        (hsupport : (j = wallU ∧ k = wallV) ∨ (j = wallV ∧ k = wallU))
        (θ : Weight 2) (hdom : θ 1 ≤ θ 0)
        (hrows : (lam j = 0 ∧ ((θ 0 = lam k ∧ θ 1 = 0) ∨ (θ 0 = lam k + 1 ∧ θ 1 = 1))) ∨
          (lam j = 1 ∧ ((θ 0 = lam k ∧ θ 1 = 1) ∨ (θ 0 = lam k + 1 ∧ θ 1 = 0))))
        (hminus : lam j = 0 → minusculeShiftDegree σ = -1 → θ 0 = lam k ∧ θ 1 = 0) :
        (θ 0 = max (lam j) (lam k) ∧ θ 1 = min (lam j) (lam k)) ∨
          (((exchangeThreshold (lam j) (lam k) θ : ℝ) : ℂ) - wallParameter) /
            (exchangeThreshold (lam j) (lam k) θ + wallParameter) ≠ 0 := by
      have hparameter :
          (k ∉ F.moving ∧ wallParameter = F.exponentsAt t.val j - F.exponentsAt t.val k) ∨
            wallParameter = F.exponentsAt t.val j + F.exponentsAt t.val k := by
        rcases hActiveRootCases wallP wallQ hWallActive with
          ⟨a, b, hp, hq, ha, _⟩ | ⟨a, b, hp, hq, _, hb⟩ | ⟨a, b, hp, hq, _⟩
        · simp only [id_eq, wallU, wallV, hp, hq, Sum.elim_inl] at hsupport
          rcases hsupport with ⟨hj', _⟩ | ⟨hj', hk'⟩
          · exact (ha (hj' ▸ hj)).elim
          · left
            rw [hj', hk']
            exact ⟨ha, by simp only [Algebra.algebraMap_self_apply, wallParameter, hp, hq, OrdinaryInduction.splitDiagonalWeights, Sum.elim_inl]⟩
        · simp only [id_eq, wallU, wallV, hp, hq, Sum.elim_inr] at hsupport
          rcases hsupport with ⟨hj', hk'⟩ | ⟨hj', _⟩
          · left
            rw [hj', hk']
            exact ⟨hb, by simp only [Algebra.algebraMap_self_apply, wallParameter, hp, hq, OrdinaryInduction.splitDiagonalWeights,
              Sum.elim_inr, neg_sub_neg]⟩
          · exact (hb (hj' ▸ hj)).elim
        · right
          simp only [id_eq, wallU, wallV, hp, hq, Sum.elim_inl, Sum.elim_inr] at hsupport
          rcases hsupport with ⟨hj', hk'⟩ | ⟨hj', hk'⟩ <;>
            simp only [Algebra.algebraMap_self_apply, wallParameter, hp, hq, hj', hk', OrdinaryInduction.splitDiagonalWeights,
              Sum.elim_inl, Sum.elim_inr, sub_neg_eq_add, add_comm]
      rcases hparameter with ⟨hk, he⟩ | he
      · rw [he]
        exact hExchangeAdditional (lam j) (lam k) θ hdom hrows _ (hFixedExchangeBounds hj hk).1
      · rw [he]
        by_cases hk : k ∈ F.moving
        · simpa only [Complex.ofReal_add] using hMovingExchangeRegular hj hk θ hdom hrows hminus
        · exact hExchangeAdditional (lam j) (lam k) θ hdom hrows _ (hFixedExchangeBounds hj hk).2
    rcases m with _ | residualRank
    case' zero => let m := 0
    case' succ => let m := residualRank + 1
    all_goals
      let positivePredecessor := match m with
        | 0 => n
        | r + 1 => s + r
      letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ)
          (Fin detectingPositive.dim → ℂ) := LieRingModule.compLieHom _
        (quaternionicCompactMatrixLieHom (s + m) detectingPositive.action)
      letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ)
          (Fin detectingPositive.dim → ℂ) := LieModule.compLieHom _
        (quaternionicCompactMatrixLieHom (s + m) detectingPositive.action)
      letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin s) ℂ)
          (Fin detectingNegative.dim → ℂ) := LieRingModule.compLieHom _
        (quaternionicCompactMatrixLieHom s detectingNegative.action)
      letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin s) ℂ)
          (Fin detectingNegative.dim → ℂ) := LieModule.compLieHom _
        (quaternionicCompactMatrixLieHom s detectingNegative.action)
      letI : LieRingModule
          (LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ × LieAlgebra.Symplectic.sp (Fin s) ℂ)
          ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :=
        LieRingModule.compLieHom _ (exchangeTensorCompactLieAction
          (p := positivePredecessor) (q := n)
          (V := Fin detectingPositive.dim → ℂ) (W := Fin detectingNegative.dim → ℂ))
      letI : LieModule ℂ
          (LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ × LieAlgebra.Symplectic.sp (Fin s) ℂ)
          ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :=
        LieModule.compLieHom _ (exchangeTensorCompactLieAction
          (p := positivePredecessor) (q := n)
          (V := Fin detectingPositive.dim → ℂ) (W := Fin detectingNegative.dim → ℂ))
      obtain ⟨positiveHighest, hpne, hpCartan, hpNil⟩ := hDetectingPositiveHighest
      obtain ⟨negativeHighest, hnne, hnCartan, hnNil⟩ := hDetectingNegativeHighest
      have hpHighest : IsHighestWeightVector (minusculeCartan (I := Fin (s + m)))
          (minusculePositiveAlgebra positivePredecessor)
          (minusculeRowWeight (fun j ↦ (detectingPositiveRow j : ℂ))) positiveHighest := by
        refine ⟨hpne, (LieModule.mem_weightSpace _ _).mpr hpCartan, ?_⟩
        intro X hX
        exact hpNil ⟨X, (congrArg (fun L ↦ X ∈ L)
          (chosenMinusculeStandardPositiveElement_positiveAlgebra positivePredecessor)).mp hX⟩
      have hnHighest : IsHighestWeightVector (minusculeCartan (I := Fin s))
          (minusculePositiveAlgebra n)
          (minusculeRowWeight (fun j ↦ (detectingNegativeRow j : ℂ))) negativeHighest := by
        refine ⟨hnne, (LieModule.mem_weightSpace _ _).mpr hnCartan, ?_⟩
        intro X hX
        exact hnNil ⟨X, (congrArg (fun L ↦ X ∈ L)
          (chosenMinusculeStandardPositiveElement_positiveAlgebra n)).mp hX⟩
      have hDetectingTensorLieLinear :
          (exchangeTensorCompactLieAction (p := positivePredecessor) (q := n)
            (V := Fin detectingPositive.dim → ℂ) (W := Fin detectingNegative.dim → ℂ)).toLinearMap =
              detectingTensorAction :=
        exchangeTensorCompactLieAction_toLinearMap
          (p := positivePredecessor) (q := n)
          (V := Fin detectingPositive.dim → ℂ) (W := Fin detectingNegative.dim → ℂ)
      letI endLocalTensorRing (a : QuaternionicOrdinaryChamber s) :
          LieRingModule (endTensorLocalLie a)
            ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :=
        LieRingModule.compLieHom _ (endTensorLocalLie a).incl
      letI endLocalTensorModule (a : QuaternionicOrdinaryChamber s) :
          LieModule ℂ (endTensorLocalLie a)
            ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :=
        LieModule.compLieHom _ (endTensorLocalLie a).incl
      let endComplementEnd (a : QuaternionicOrdinaryChamber s) :
          ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) →ₗ⁅ℂ,endTensorLocalLie a⁆
            ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) := by
        let A := exchangeTensorCompactLieAction (p := positivePredecessor) (q := n)
          (V := Fin detectingPositive.dim → ℂ) (W := Fin detectingNegative.dim → ℂ)
        refine { A (endComplementPair a) with map_lie' := fun {X v} ↦ ?_ }
        have hz : ⁅A (endComplementPair a), A X.val⁆ = 0 :=
          (A.map_lie _ _).symm.trans
            ((congrArg A (hEndComplementCommutes a X)).trans A.map_zero)
        exact sub_eq_zero.mp (congrArg (fun T : Module.End ℂ
          ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) ↦ T v) hz)
      let endComplementWeightSpace (a : QuaternionicOrdinaryChamber s) (b : ℕ) :=
        (endComplementEnd a - (b : ℂ) • LieModuleHom.id).ker
      have hEndComplementWeightMem (a : QuaternionicOrdinaryChamber s) (b : ℕ)
          (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :
          w ∈ endComplementWeightSpace a b ↔
            detectingTensorAction (endComplementPair a) w = (b : ℂ) • w := by
        have he := congrArg (fun T ↦ T (endComplementPair a) w) hDetectingTensorLieLinear
        change (exchangeTensorCompactLieAction (p := positivePredecessor) (q := n)
            (V := Fin detectingPositive.dim → ℂ) (W := Fin detectingNegative.dim → ℂ)
              (endComplementPair a) w - (b : ℂ) • w = 0) ↔ _
        exact sub_eq_zero.trans (iff_of_eq (congrArg (fun z ↦ z = (b : ℂ) • w) he))

      have hEndDetectedConstituent (a : QuaternionicOrdinaryChamber s)
          (f : TauCeti.Comodule.Hom ℂ globalCoordinates
            (Fin τ.dim → ℂ) (chamberFamily t.val a).V) (hf : f ≠ 0) :
          ∃ T : LieSubmodule ℂ (endTensorLocalLie a)
              ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)),
            T ≤ endComplementWeightSpace a
              (∑ j ∈ Finset.univ.erase (a.1.symm (0 : Fin s)), lam j) ∧
            LieModule.IsIrreducible ℂ (endTensorLocalLie a) T ∧
            (endTensorFrobeniusMap a f).comp T.incl.toLinearMap ≠ 0 := by
        let K := endComplementWeightSpace a
          (∑ j ∈ Finset.univ.erase (a.1.symm (0 : Fin s)), lam j)
        obtain ⟨w, hw, hFw, hweight⟩ := hEndTensorHighest a f hf
        have hwK : w ∈ K := (hEndComplementWeightMem a _ w).mpr hweight
        have hFK : (endTensorFrobeniusMap a f).comp K.incl.toLinearMap ≠ 0 := by
          intro hzero
          have he := LinearMap.congr_fun hzero ⟨w, hwK⟩
          change endTensorFrobeniusMap a f w = 0 at he
          have hhighest := hFw.symm.trans he
          apply (one_ne_zero : (1 : ℂ) ≠ 0)
          simpa only [quaternionicLineFirstCoefficient_highest, map_zero] using
            congrArg (quaternionicLineFirstCoefficient
              (quaternionicChamberDegrees a lam 0)) hhighest
        obtain ⟨h, hsym, hadj, hpos⟩ :=
          quaternionicCompact_exists_positive_adjoint_form (s + m) detectingPositive.action
        obtain ⟨k, ksym, kadj, kpos⟩ :=
          quaternionicCompact_exists_positive_adjoint_form s detectingNegative.action
        letI : InnerProductSpace.Core ℂ (Fin detectingPositive.dim → ℂ) :=
          positiveHermitianCore h hsym hpos
        letI : NormedAddCommGroup (Fin detectingPositive.dim → ℂ) :=
          InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
        letI : SeminormedAddCommGroup (Fin detectingPositive.dim → ℂ) :=
          InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
        letI : InnerProductSpace ℂ (Fin detectingPositive.dim → ℂ) :=
          InnerProductSpace.ofCore inferInstance
        letI : InnerProductSpace.Core ℂ (Fin detectingNegative.dim → ℂ) :=
          positiveHermitianCore k ksym kpos
        letI : NormedAddCommGroup (Fin detectingNegative.dim → ℂ) :=
          InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
        letI : SeminormedAddCommGroup (Fin detectingNegative.dim → ℂ) :=
          InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
        letI : InnerProductSpace ℂ (Fin detectingNegative.dim → ℂ) :=
          InnerProductSpace.ofCore inferInstance
        have hV (X : LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ)
            (u v : Fin detectingPositive.dim → ℂ) :
            inner ℂ ⁅X, u⁆ v = inner ℂ u ⁅compactSymplecticAdjoint X, v⁆ := by
          change h (quaternionicCompactMatrixAction (s + m) detectingPositive.action X u) v =
            h u (quaternionicCompactMatrixAction (s + m) detectingPositive.action
              (compactSymplecticAdjoint X) v)
          exact hadj X u v
        have hW (X : LieAlgebra.Symplectic.sp (Fin s) ℂ)
            (u v : Fin detectingNegative.dim → ℂ) :
            inner ℂ ⁅X, u⁆ v = inner ℂ u ⁅compactSymplecticAdjoint X, v⁆ := by
          change k (quaternionicCompactMatrixAction s detectingNegative.action X u) v =
            k u (quaternionicCompactMatrixAction s detectingNegative.action
              (compactSymplecticAdjoint X) v)
          exact kadj X u v
        have hlocalAdjoint (X : endTensorLocalLie a)
            (u v : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :
            inner ℂ ⁅X, u⁆ v = inner ℂ u ⁅endTensorLocalAdjoint a X, v⁆ :=
          exchangeTensorCompactLieAction_adjoint (p := positivePredecessor) (q := n)
            hV hW X.val u v
        exact exists_irreducible_lieSubmodule_detected_of_adjoint
          (endTensorLocalAdjoint a) hlocalAdjoint K (endTensorFrobeniusMap a f) hFK
      have hDetectingPositiveDefining :
          ∃ E : (Fin detectingPositive.dim → ℂ) ≃ₗ[ℂ] (Fin (s + m) ⊕ Fin (s + m) → ℂ),
            ∀ (X : LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ) (v : Fin detectingPositive.dim → ℂ),
              E (quaternionicCompactMatrixAction (s + m) detectingPositive.action X v) =
                X.val.mulVec (E v) := by
        let g := LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ
        let U := (Fin (s + m) ⊕ Fin (s + m) → ℂ)
        letI : LieRingModule g U := LieRingModule.compLieHom U minusculeDefiningLieHom
        letI : LieModule ℂ g U := LieModule.compLieHom U minusculeDefiningLieHom
        letI : LieModule.IsIrreducible ℂ g (Fin detectingPositive.dim → ℂ) :=
          originalCompactType_symplecticIrreducible (s + m) detectingPositive
        let t : U := Pi.single (.inl (⟨0, by omega⟩ : Fin (s + m))) 1
        let N := LieSubmodule.lieSpan ℂ g {t}
        have ht : IsHighestWeightVector (minusculeCartan (I := Fin (s + m)))
            (minusculePositiveAlgebra positivePredecessor)
            (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin (s + m)))) t :=
          minusculeDefining_first_highest positivePredecessor
        have hNtop : N = ⊤ := minusculeDefining_lieSpan_basis_eq_top (⟨0, by omega⟩ : Fin (s + m))
        letI : LieModule.IsIrreducible ℂ g N := isIrreducible_lieSpan_symplectic_highest _ t ht
        let tN : N := ⟨t, LieSubmodule.subset_lieSpan (Set.mem_singleton _)⟩
        have htN : IsHighestWeightVector (minusculeCartan (I := Fin (s + m)))
            (minusculePositiveAlgebra positivePredecessor)
            (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin (s + m)))) tN :=
          highestWeightVector_of_injective_lieHom _ _ _ N.incl
            (fun x y he ↦ Subtype.ext he) tN ht
        have hp : IsHighestWeightVector (minusculeCartan (I := Fin (s + m)))
            (minusculePositiveAlgebra positivePredecessor)
            (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin (s + m)))) positiveHighest := by
          exact (congrArg (fun χ ↦ IsHighestWeightVector (minusculeCartan (I := Fin (s + m)))
            (minusculePositiveAlgebra positivePredecessor) χ positiveHighest) hDetectingPositiveWeight).mp hpHighest
        obtain ⟨_, _, H, _, _, hregular, hpositive⟩ := exists_minusculePositiveAlgebra positivePredecessor
        have hpRoot : IsHighestWeightVector (minusculeCartan (I := Fin (s + m)))
            (positiveRootSubalgebra (minusculeCartan (I := Fin (s + m))) H)
            (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin (s + m)))) positiveHighest :=
          hpositive ▸ hp
        have htRoot : IsHighestWeightVector (minusculeCartan (I := Fin (s + m)))
            (positiveRootSubalgebra (minusculeCartan (I := Fin (s + m))) H)
            (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin (s + m)))) tN :=
          hpositive ▸ htN
        obtain ⟨e, _⟩ := exists_lieModuleEquiv_of_same_root_highestWeight
          (minusculeCartan (I := Fin (s + m))) H hregular
          (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin (s + m))))
          positiveHighest tN hpRoot htRoot
        let F₀ := N.incl.comp e.toLieModuleHom
        have hinj : Function.Injective F₀ := fun _ _ he ↦ e.injective (Subtype.ext he)
        have hsurj : Function.Surjective F₀ := by
          intro v
          let vN : N := ⟨v, by rw [hNtop]; trivial⟩
          refine ⟨e.symm vN, ?_⟩
          exact congrArg Subtype.val (e.apply_symm_apply vN)
        let E := LinearEquiv.ofBijective F₀.toLinearMap ⟨hinj, hsurj⟩
        refine ⟨E, fun X v ↦ ?_⟩
        exact F₀.map_lie X v
      obtain ⟨detectingPositiveDefining, hDetectingPositiveDefining⟩ := hDetectingPositiveDefining
      have hEndPositiveDegreeZeroOrOne (a : QuaternionicOrdinaryChamber s) (d : ℕ)
          (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ))
          (hw : w ≠ 0)
          (he : (quaternionicCompactMatrixAction (s + m) detectingPositive.action
            (endTensorPositiveBlocks a
              ((minusculeDiagonal (fun _ : Fin (1 + m) ↦ (1 : ℂ))).val, 0))).rTensor
                (Fin detectingNegative.dim → ℂ) w = (d : ℂ) • w) : d = 0 ∨ d = 1 := by
        let X := endTensorPositiveBlocks a
          ((minusculeDiagonal (fun _ : Fin (1 + m) ↦ (1 : ℂ))).val, 0)
        let A := quaternionicCompactMatrixAction (s + m) detectingPositive.action X
        let B := A.rTensor (Fin detectingNegative.dim → ℂ)
        have hX : X.val * X.val * X.val = X.val := hEndPositiveTotalCubic a
        have hA (v : Fin detectingPositive.dim → ℂ) : A (A (A v)) = A v := by
          apply detectingPositiveDefining.injective
          simp only [A, hDetectingPositiveDefining, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hX]
        have hB (v : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :
            B (B (B v)) = B v := by
          induction v using TensorProduct.induction_on with
          | zero => simp only [map_zero]
          | tmul v z => simp only [B, LinearMap.rTensor_tmul, hA]
          | add u v hu hv => simp only [map_add, hu, hv]
        have hscalar : (((d : ℂ) * d * d) - d) • w = 0 := by
          change B w = (d : ℂ) • w at he
          have hd := hB w
          simp only [he, map_smul, smul_smul, ← mul_assoc] at hd
          exact (sub_smul ((d : ℂ) * d * d) (d : ℂ) w).trans (sub_eq_zero.mpr hd)
        have hcoefficient : ((d : ℂ) * d * d) - d = 0 :=
          (smul_eq_zero.mp hscalar).resolve_right hw
        have hproduct : (d : ℂ) * ((d : ℂ) - 1) * ((d : ℂ) + 1) = 0 := by
          calc
            _ = ((d : ℂ) * d * d) - d := by ring
            _ = 0 := hcoefficient
        rcases mul_eq_zero.mp hproduct with h | h
        · rcases mul_eq_zero.mp h with h | h
          · left
            exact_mod_cast h
          · right
            have hd : (d : ℂ) = 1 := sub_eq_zero.mp h
            exact_mod_cast hd
        · have hd : d + 1 = 0 := by exact_mod_cast h
          omega
      have hEndDetectedProductIrreducibility (a : QuaternionicOrdinaryChamber s)
          (T : LieSubmodule ℂ (endTensorLocalLie a)
            ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)))
          (hi : LieModule.IsIrreducible ℂ (endTensorLocalLie a) T) :
          let r := (LieModule.toEnd ℂ (endTensorLocalLie a) T).comp
            (endTensorLocalEquiv a).toLieHom
          letI : LieRingModule
              (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ × LieAlgebra.Symplectic.sp (Fin 1) ℂ) T :=
            LieRingModule.compLieHom T r
          letI : LieModule ℂ
              (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ × LieAlgebra.Symplectic.sp (Fin 1) ℂ) T :=
            LieModule.compLieHom T r
          LieModule.IsIrreducible ℂ
            (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ × LieAlgebra.Symplectic.sp (Fin 1) ℂ) T := by
        letI : LieModule.IsIrreducible ℂ (endTensorLocalLie a) T := hi
        letI : Nontrivial T := LieModule.nontrivial_of_isIrreducible ℂ (endTensorLocalLie a) T
        exact lieIrreducible_pullback_equiv (endTensorLocalEquiv a)
      have hEndLocalActionOriginal (a : QuaternionicOrdinaryChamber s)
          (T : LieSubmodule ℂ (endTensorLocalLie a)
            ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)))
          (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ × LieAlgebra.Symplectic.sp (Fin 1) ℂ)
          (u : T) :
          ((LieModule.toEnd ℂ (endTensorLocalLie a) T) (endTensorLocalEquiv a X) u).val =
            detectingTensorAction (endTensorLocalHom a X) u.val := by
        change exchangeTensorCompactLieAction (p := positivePredecessor) (q := n)
            (V := Fin detectingPositive.dim → ℂ) (W := Fin detectingNegative.dim → ℂ)
              (endTensorLocalHom a X) u.val = _
        exact congrArg (fun A ↦ A (endTensorLocalHom a X) u.val) hDetectingTensorLieLinear
      have hEndModelActionsCommute (a : QuaternionicOrdinaryChamber s)
          (T : LieSubmodule ℂ (endTensorLocalLie a)
            ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ))) :
          let R := (LieModule.toEnd ℂ (endTensorLocalLie a) T).comp
            (endTensorLocalEquiv a).toLieHom
          let P := R.comp ((LieHom.inl ℂ
            (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
            (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp endPositiveStandardEquiv.toLieHom)
          let Q := R.comp (LieHom.inr ℂ
            (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
            (LieAlgebra.Symplectic.sp (Fin 1) ℂ))
          ∀ (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ)
            (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ), Commute (P X) (Q Y) := by
        intro R P Q X Y
        apply sub_eq_zero.mp
        have hz : ⁅(endPositiveStandardEquiv X, (0 : LieAlgebra.Symplectic.sp (Fin 1) ℂ)),
            ((0 : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ), Y)⁆ =
            (0 : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ × LieAlgebra.Symplectic.sp (Fin 1) ℂ) :=
          Prod.ext (lie_zero (endPositiveStandardEquiv X)) (zero_lie Y)
        have h := R.map_lie (endPositiveStandardEquiv X, 0) (0, Y)
        exact h.symm.trans ((congrArg R hz).trans R.map_zero)
      set_option synthInstance.maxHeartbeats 100000 in
      have hEndPositiveHighestDegreeSmall (a : QuaternionicOrdinaryChamber s)
          (T : LieSubmodule ℂ (endTensorLocalLie a)
            ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ))) :
          let R := (LieModule.toEnd ℂ (endTensorLocalLie a) T).comp
            (endTensorLocalEquiv a).toLieHom
          let P := R.comp ((LieHom.inl ℂ
            (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
            (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp endPositiveStandardEquiv.toLieHom)
          ∀ (ξ : Weight (m + 1)) (u : T), u ≠ 0 →
            (∀ H : minusculeCartan (I := Fin (m + 1)), P H.val u =
              minusculeRowWeight (fun j ↦ (ξ j : ℂ)) H • u) →
            (∑ j, ξ j) = 0 ∨ (∑ j, ξ j) = 1 := by
        intro R P ξ u hu hcartan
        let H₁ := (minusculeDiagonal (fun _ : Fin (1 + m) ↦ (1 : ℂ))).val
        have hp : R (H₁, 0) u = ((∑ j, ξ j : ℕ) : ℂ) • u :=
          hPositiveTotalAction R ξ u hcartan
        have hune : u.val ≠ 0 := by intro hzero; exact hu (Subtype.ext hzero)
        apply hEndPositiveDegreeZeroOrOne a (∑ j, ξ j) u.val hune
        have h := (hEndLocalActionOriginal a T (H₁, 0) u).symm.trans (congrArg Subtype.val hp)
        let A := quaternionicCompactMatrixAction (s + m) detectingPositive.action
          (endTensorPositiveBlocks a (H₁, 0))
        let B := (LinearMap.lTensorHom (Fin detectingPositive.dim → ℂ)).comp
          (quaternionicCompactMatrixAction s detectingNegative.action)
        change A.rTensor (Fin detectingNegative.dim → ℂ) u.val +
          B (endTensorNegativeBlocks a 0) u.val = ((∑ j, ξ j : ℕ) : ℂ) • u.val at h
        rw [map_zero, map_zero, LinearMap.zero_apply] at h
        exact (add_zero (A.rTensor (Fin detectingNegative.dim → ℂ) u.val)).symm.trans h
      have hEndPositiveHighestRowClassified (a : QuaternionicOrdinaryChamber s)
          (T : LieSubmodule ℂ (endTensorLocalLie a)
            ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ))) :
          let R := (LieModule.toEnd ℂ (endTensorLocalLie a) T).comp
            (endTensorLocalEquiv a).toLieHom
          let P := R.comp ((LieHom.inl ℂ
            (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
            (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp endPositiveStandardEquiv.toLieHom)
          ∀ (ξ : Weight (m + 1)) (u : T), Antitone ξ → u ≠ 0 →
            (∀ H : minusculeCartan (I := Fin (m + 1)), P H.val u =
              minusculeRowWeight (fun j ↦ (ξ j : ℂ)) H • u) →
            ξ = 0 ∨ ξ = Pi.single (0 : Fin (m + 1)) 1 := by
        intro R P ξ u hξ hu hcartan
        exact dominantRow_eq_zero_or_single_of_sum ξ hξ (hEndPositiveHighestDegreeSmall a T ξ u hu hcartan)
      have hEndZeroPositiveHighestFixed (a : QuaternionicOrdinaryChamber s)
          (T : LieSubmodule ℂ (endTensorLocalLie a)
            ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ))) :
          let R := (LieModule.toEnd ℂ (endTensorLocalLie a) T).comp
            (endTensorLocalEquiv a).toLieHom
          let P := R.comp ((LieHom.inl ℂ
            (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
            (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp endPositiveStandardEquiv.toLieHom)
          ∀ u : T, u ≠ 0 →
            (∀ H : minusculeCartan (I := Fin (m + 1)), P H.val u = 0) →
            (∀ X : minusculePositiveAlgebra m, P X.val u = 0) →
            ∀ X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ, P X u = 0 := by
        intro R P
        letI : Module.Finite ℂ T := Module.Finite.of_injective T.incl.toLinearMap Subtype.val_injective
        exact hZeroHighestFixed P
      have hEndPositiveTrivialFromFixedVector (a : QuaternionicOrdinaryChamber s)
          (T : LieSubmodule ℂ (endTensorLocalLie a)
            ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)))
          (hi : LieModule.IsIrreducible ℂ (endTensorLocalLie a) T) :
          let R := (LieModule.toEnd ℂ (endTensorLocalLie a) T).comp
            (endTensorLocalEquiv a).toLieHom
          let P := R.comp ((LieHom.inl ℂ
            (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
            (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp endPositiveStandardEquiv.toLieHom)
          let Q := R.comp (LieHom.inr ℂ
            (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
            (LieAlgebra.Symplectic.sp (Fin 1) ℂ))
          ∀ u : T, u ≠ 0 →
            (∀ X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ, P X u = 0) →
            ∀ (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) (v : T), P X v = 0 := by
        intro R P Q u hu hfixed
        let L := LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ × LieAlgebra.Symplectic.sp (Fin 1) ℂ
        letI : LieRingModule L T := LieRingModule.compLieHom T R
        letI : LieModule ℂ L T := LieModule.compLieHom T R
        letI : LieModule.IsIrreducible ℂ L T := hEndDetectedProductIrreducibility a T hi
        have hleft (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ) :
            R (X, 0) u = 0 := by
          obtain ⟨Y, rfl⟩ := endPositiveStandardEquiv.surjective X
          exact hfixed Y
        intro X v
        exact hLeftFactorFixed (A := LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
          (B := LieAlgebra.Symplectic.sp (Fin 1) ℂ) u hu hleft (endPositiveStandardEquiv X) v
      set_option synthInstance.maxHeartbeats 100000 in
      have hEndZeroPositiveRowTrivial (a : QuaternionicOrdinaryChamber s)
          (T : LieSubmodule ℂ (endTensorLocalLie a)
            ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)))
          (hi : LieModule.IsIrreducible ℂ (endTensorLocalLie a) T) :
          let R := (LieModule.toEnd ℂ (endTensorLocalLie a) T).comp
            (endTensorLocalEquiv a).toLieHom
          let P := R.comp ((LieHom.inl ℂ
            (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
            (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp endPositiveStandardEquiv.toLieHom)
          ∀ (ξ : Weight (m + 1)) (u : T), u ≠ 0 → ξ = 0 →
            (∀ H : minusculeCartan (I := Fin (m + 1)), P H.val u =
              minusculeRowWeight (fun j ↦ (ξ j : ℂ)) H • u) →
            (∀ X : minusculePositiveAlgebra m, P X.val u = 0) →
            ∀ (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) (v : T), P X v = 0 := by
        intro R P ξ u hu hξ hcartan hnil
        have hzero (H : minusculeCartan (I := Fin (m + 1))) : P H.val u = 0 := by
          have hw : minusculeRowWeight (fun j ↦ (ξ j : ℂ)) H = 0 := by
            simp [hξ, minusculeRowWeight]
          exact (hcartan H).trans ((congrArg (fun c : ℂ ↦ c • u) hw).trans (zero_smul ℂ u))
        have hfixed := hEndZeroPositiveHighestFixed a T u hu hzero hnil
        exact hEndPositiveTrivialFromFixedVector a T hi u hu hfixed
      have hEndPositiveTrivialOriginal (a : QuaternionicOrdinaryChamber s)
          (T : LieSubmodule ℂ (endTensorLocalLie a)
            ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ))) :
          let R := (LieModule.toEnd ℂ (endTensorLocalLie a) T).comp
            (endTensorLocalEquiv a).toLieHom
          let P := R.comp ((LieHom.inl ℂ
            (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
            (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp endPositiveStandardEquiv.toLieHom)
          (∀ (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) (u : T), P X u = 0) →
            ∀ (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ) (u : T),
              detectingTensorAction (endTensorLocalHom a (X, 0)) u.val = 0 := by
        intro R P htrivial X u
        have h := htrivial (endPositiveStandardEquiv.symm X) u
        change R (endPositiveStandardEquiv (endPositiveStandardEquiv.symm X), 0) u = 0 at h
        rw [LieEquiv.apply_symm_apply] at h
        exact (hEndLocalActionOriginal a T (X, 0) u).symm.trans (congrArg Subtype.val h)
      set_option synthInstance.maxHeartbeats 100000 in
      have hEndJointCartanDegree (a : QuaternionicOrdinaryChamber s)
          (T : LieSubmodule ℂ (endTensorLocalLie a)
            ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ))) :
          let R := (LieModule.toEnd ℂ (endTensorLocalLie a) T).comp
            (endTensorLocalEquiv a).toLieHom
          let P := R.comp ((LieHom.inl ℂ
            (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
            (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp endPositiveStandardEquiv.toLieHom)
          let Q := R.comp (LieHom.inr ℂ
            (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
            (LieAlgebra.Symplectic.sp (Fin 1) ℂ))
          ∀ (ξ : Weight (m + 1)) (r : ℕ) (u : T),
            (∀ H : minusculeCartan (I := Fin (m + 1)), P H.val u =
              minusculeRowWeight (fun j ↦ (ξ j : ℂ)) H • u) →
            (∀ H : minusculeCartan (I := Fin 1), Q H.val u =
              minusculeRowWeight (fun _ : Fin 1 ↦ (r : ℂ)) H • u) →
            detectingTensorAction (endLocalTotalPair a) u.val =
              (((∑ j, ξ j) + r : ℕ) : ℂ) • u.val := by
        intro R P Q ξ r u hpositive hnegative
        let H₁ := (minusculeDiagonal (fun _ : Fin (1 + m) ↦ (1 : ℂ))).val
        let H₂ := minusculeDiagonal (fun _ : Fin 1 ↦ (1 : ℂ))
        have hp : R (H₁, 0) u = ((∑ j, ξ j : ℕ) : ℂ) • u :=
          hPositiveTotalAction R ξ u hpositive
        have hn : R (0, H₂.val) u = (r : ℂ) • u := by
          have h := hnegative H₂
          simp only [H₂, minusculeRowWeight_diagonal, mul_one, Fin.sum_univ_one] at h
          exact h
        have hsum : (H₁, H₂.val) = (H₁, 0) + (0, H₂.val) := by
          apply Prod.ext <;> simp
        have ht : R (H₁, H₂.val) u = (((∑ j, ξ j) + r : ℕ) : ℂ) • u := by
          exact add_cartan_degrees R.toLinearMap (u := u) (d := ∑ j, ξ j) (b := r)
            hsum hp hn
        rw [hEndLocalTotalOriginal]
        exact (hEndLocalActionOriginal a T (H₁, H₂.val) u).symm.trans
          (congrArg Subtype.val ht)
      have hActualEndDetectedConstituent (hEnd : wallU = wallV) :=
        hEndDetectedConstituent (galleryChamber i.castSucc) kernelMap hKernelNonzero
      set_option synthInstance.maxHeartbeats 100000 in
      have hActualEndPositiveHighest (hEnd : wallU = wallV) :
          let T := (hActualEndDetectedConstituent hEnd).choose
          let R := (LieModule.toEnd ℂ (endTensorLocalLie (galleryChamber i.castSucc)) T).comp
            (endTensorLocalEquiv (galleryChamber i.castSucc)).toLieHom
          let P := R.comp ((LieHom.inl ℂ
            (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
            (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp endPositiveStandardEquiv.toLieHom)
          let Q := R.comp (LieHom.inr ℂ
            (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
            (LieAlgebra.Symplectic.sp (Fin 1) ℂ))
          ∃ (r : ℕ) (u : T), u ≠ 0 ∧
              (∀ H : minusculeCartan (I := Fin (m + 1)), P H.val u =
                minusculeSignedWeight (.inl (0 : Fin (m + 1))) H • u) ∧
              (∀ X : minusculePositiveAlgebra m, P X.val u = 0) ∧
              (∀ H : minusculeCartan (I := Fin 1), Q H.val u =
                minusculeRowWeight (fun _ : Fin 1 ↦ (r : ℂ)) H • u) ∧
              (∀ X : minusculePositiveAlgebra 0, Q X.val u = 0) := by
        intro T R P Q
        letI : LieModule.IsIrreducible ℂ (endTensorLocalLie (galleryChamber i.castSucc)) T :=
          (hActualEndDetectedConstituent hEnd).choose_spec.2.1
        letI : Nontrivial T := LieModule.nontrivial_of_isIrreducible ℂ
          (endTensorLocalLie (galleryChamber i.castSucc)) T
        letI : Module.Finite ℂ T := Module.Finite.of_injective T.incl.toLinearMap Subtype.val_injective
        obtain ⟨ξ, hξ, r, u, hu, hp, hpnil, hn, hnnil⟩ :=
          hCommutingHighest P Q (hEndModelActionsCommute (galleryChamber i.castSucc) T)
        rcases hEndPositiveHighestRowClassified (galleryChamber i.castSucc) T ξ u hξ hu hp with
          hzero | hfirst
        · have htrivial := hEndPositiveTrivialOriginal (galleryChamber i.castSucc) T
            (hEndZeroPositiveRowTrivial (galleryChamber i.castSucc) T
              (hActualEndDetectedConstituent hEnd).choose_spec.2.1 ξ u hu hzero hp hpnil)
          exfalso
          apply (hActualEndDetectedConstituent hEnd).choose_spec.2.2
          refine LinearMap.ext fun v ↦ ?_
          change endTensorFrobeniusMap (galleryChamber i.castSucc) kernelMap v.val = 0
          exact hEndKernelPositiveTensorZero hEnd v.val (fun X ↦ htrivial X v)
        · have hweight : minusculeRowWeight
              (fun j : Fin (m + 1) ↦ ((Pi.single (0 : Fin (m + 1)) 1 : Weight (m + 1)) j : ℂ)) =
              minusculeSignedWeight (.inl (0 : Fin (m + 1))) := by
            simp [minusculeRowWeight, minusculeSignedWeight, Pi.single_apply, ite_smul]
          refine ⟨r, u, hu, ?_, hpnil, hn, hnnil⟩
          intro H
          have h := hp H
          rw [hfirst, hweight] at h
          exact h
      have hEndTotalDegreeBound (a : QuaternionicOrdinaryChamber s)
          (d b : ℕ)
          (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ))
          (hw : w ≠ 0)
          (hlocal : detectingTensorAction (endLocalTotalPair a) w = (d : ℂ) • w)
          (hrest : detectingTensorAction (endComplementPair a) w = (b : ℂ) • w) :
          d + b ≤ 1 + ∑ j, detectingNegativeRow j := by
        letI : LieModule.IsIrreducible ℂ (LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ)
            (Fin detectingPositive.dim → ℂ) :=
          originalCompactType_symplecticIrreducible (s + m) detectingPositive
        letI : LieModule.IsIrreducible ℂ (LieAlgebra.Symplectic.sp (Fin s) ℂ)
            (Fin detectingNegative.dim → ℂ) :=
          originalCompactType_symplecticIrreducible s detectingNegative
        let H₁ := (minusculeDiagonal (fun _ : Fin (s + m) ↦ (1 : ℂ))).val
        let H₂ := (minusculeDiagonal (fun _ : Fin s ↦ (1 : ℂ))).val
        have hsum : endLocalTotalPair a + endComplementPair a = (H₁, H₂) := sub_add_cancel _ _
        have hweight : detectingTensorAction (H₁, H₂) w = ((d + b : ℕ) : ℂ) • w := by
          exact add_cartan_degrees detectingTensorAction (u := w) (d := d) (b := b)
            hsum.symm hlocal hrest
        obtain ⟨hA, hAbound⟩ :=
          minuscule_total_spectral_bounds detectingPositiveRow positiveHighest hpHighest
        obtain ⟨hB, hBbound⟩ :=
          minuscule_total_spectral_bounds detectingNegativeRow negativeHighest hnHighest
        have hb := tensor_sum_eigenvalue_realPart_le
          (LieModule.toEnd ℂ (LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ)
            (Fin detectingPositive.dim → ℂ) H₁)
          (LieModule.toEnd ℂ (LieAlgebra.Symplectic.sp (Fin s) ℂ)
            (Fin detectingNegative.dim → ℂ) H₂)
          (∑ j, (detectingPositiveRow j : ℝ)) (∑ j, (detectingNegativeRow j : ℝ))
          hA hB hAbound hBbound ((d + b : ℕ) : ℂ) w hw hweight
        have hr : ((d + b : ℕ) : ℝ) ≤
            (((∑ j, detectingPositiveRow j) + (∑ j, detectingNegativeRow j) : ℕ) : ℝ) := by
          simpa only [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_sum] using hb
        rw [hDetectingPositiveDegree] at hr
        exact_mod_cast hr
      have hEndLocalSignedDegreeBound (a : QuaternionicOrdinaryChamber s) (d : ℕ)
          (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ))
          (hw : w ≠ 0)
          (hlocal : detectingTensorAction (endLocalTotalPair a) w = (d : ℂ) • w)
          (hrest : detectingTensorAction (endComplementPair a) w =
            ((∑ j ∈ Finset.univ.erase (a.1.symm (0 : Fin s)), lam j : ℕ) : ℂ) • w) :
          (d : ℤ) ≤ (quaternionicChamberDegrees a lam 0 : ℤ) + minusculeShiftDegree σ + 1 := by
        have hd := hEndTotalDegreeBound a d
          (∑ j ∈ Finset.univ.erase (a.1.symm (0 : Fin s)), lam j) w hw hlocal hrest
        have hnegative : ((∑ j, detectingNegativeRow j : ℕ) : ℤ) =
            ((∑ j, lam j : ℕ) : ℤ) + minusculeShiftDegree σ := by
          rw [Nat.cast_sum]
          simp_rw [hDetectingNegativeCast]
          exact minusculeShift_sum lam σ
        have hrow : (∑ j ∈ Finset.univ.erase (a.1.symm (0 : Fin s)), lam j) +
            lam (a.1.symm 0) = ∑ j, lam j :=
          Finset.sum_erase_add _ _ (Finset.mem_univ _)
        have hz : (d : ℤ) +
            ((∑ j ∈ Finset.univ.erase (a.1.symm (0 : Fin s)), lam j : ℕ) : ℤ) ≤
              1 + ((∑ j, detectingNegativeRow j : ℕ) : ℤ) := by exact_mod_cast hd
        rw [hnegative] at hz
        change (d : ℤ) ≤ (lam (a.1.symm 0) : ℤ) + minusculeShiftDegree σ + 1
        have hrowZ : ((∑ j ∈ Finset.univ.erase (a.1.symm (0 : Fin s)), lam j : ℕ) : ℤ) +
            (lam (a.1.symm 0) : ℤ) = ((∑ j, lam j : ℕ) : ℤ) := by exact_mod_cast hrow
        omega
      have hEndNegativeDegreeBound (a : QuaternionicOrdinaryChamber s) (r : ℕ)
          (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ))
          (hw : w ≠ 0)
          (hlocal : detectingTensorAction (endLocalTotalPair a) w = ((1 + r : ℕ) : ℂ) • w)
          (hrest : detectingTensorAction (endComplementPair a) w =
            ((∑ j ∈ Finset.univ.erase (a.1.symm (0 : Fin s)), lam j : ℕ) : ℂ) • w) :
          (r : ℤ) ≤ (quaternionicChamberDegrees a lam 0 : ℤ) + minusculeShiftDegree σ := by
        have h := hEndLocalSignedDegreeBound a (1 + r) w hw hlocal hrest
        push_cast at h
        omega
      set_option synthInstance.maxHeartbeats 100000 in
      have hActualEndJointDegreeBound (hEnd : wallU = wallV) :
          let T := (hActualEndDetectedConstituent hEnd).choose
          let R := (LieModule.toEnd ℂ (endTensorLocalLie (galleryChamber i.castSucc)) T).comp
            (endTensorLocalEquiv (galleryChamber i.castSucc)).toLieHom
          let P := R.comp ((LieHom.inl ℂ
            (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
            (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp endPositiveStandardEquiv.toLieHom)
          let Q := R.comp (LieHom.inr ℂ
            (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
            (LieAlgebra.Symplectic.sp (Fin 1) ℂ))
          ∃ (r : ℕ) (u : T), u ≠ 0 ∧
              (∀ H : minusculeCartan (I := Fin (m + 1)), P H.val u =
                minusculeSignedWeight (.inl (0 : Fin (m + 1))) H • u) ∧
              (∀ X : minusculePositiveAlgebra m, P X.val u = 0) ∧
              (∀ H : minusculeCartan (I := Fin 1), Q H.val u =
                minusculeRowWeight (fun _ : Fin 1 ↦ (r : ℂ)) H • u) ∧
              (∀ X : minusculePositiveAlgebra 0, Q X.val u = 0) ∧
              detectingTensorAction (endLocalTotalPair (galleryChamber i.castSucc)) u.val =
                ((1 + r : ℕ) : ℂ) • u.val ∧
              detectingTensorAction (endComplementPair (galleryChamber i.castSucc)) u.val =
                ((∑ j ∈ Finset.univ.erase ((galleryChamber i.castSucc).1.symm (0 : Fin s)),
                  lam j : ℕ) : ℂ) • u.val ∧
              (r : ℤ) ≤
                (quaternionicChamberDegrees (galleryChamber i.castSucc) lam 0 : ℤ) +
                  minusculeShiftDegree σ ∧
              ((quaternionicChamberDegrees (galleryChamber i.castSucc) lam 0 = 0 ∧
                  minusculeShiftDegree σ = 1 ∧ r ≤ 1) ∨
                (quaternionicChamberDegrees (galleryChamber i.castSucc) lam 0 = 1 ∧
                  minusculeShiftDegree σ = -1 ∧ r = 0)) := by
        intro T R P Q
        obtain ⟨r, u, hu, hp, hpnil, hn, hnnil⟩ := hActualEndPositiveHighest hEnd
        let ξ : Weight (m + 1) := Pi.single 0 1
        have hweight : minusculeRowWeight (fun j : Fin (m + 1) ↦ (ξ j : ℂ)) =
            minusculeSignedWeight (.inl (0 : Fin (m + 1))) := by
          simp [ξ, minusculeRowWeight, minusculeSignedWeight, Pi.single_apply, ite_smul]
        have hp' (H : minusculeCartan (I := Fin (m + 1))) :
            P H.val u = minusculeRowWeight (fun j ↦ (ξ j : ℂ)) H • u := by
          simpa only [hweight] using hp H
        have hlocal := hEndJointCartanDegree (galleryChamber i.castSucc) T ξ r u hp' hn
        have hsum : (∑ j, ξ j) = 1 := by simp [ξ]
        rw [hsum] at hlocal
        have hune : u.val ≠ 0 := by
          intro hzero
          exact hu (Subtype.ext hzero)
        have hrest := (hEndComplementWeightMem (galleryChamber i.castSucc) _ u.val).mp
          ((hActualEndDetectedConstituent hEnd).choose_spec.1 u.property)
        have hbound := hEndNegativeDegreeBound
          (galleryChamber i.castSucc) r u.val hune hlocal hrest
        refine ⟨r, u, hu, hp, hpnil, hn, hnnil, hlocal, hrest, hbound, ?_⟩
        by_cases hk : quaternionicChamberDegrees (galleryChamber i.castSucc) lam 0 = 0
        · have hsign : minusculeShiftDegree σ = 1 := by
            rcases hDetectingShiftCases with hminus | hplus
            · have he := hminus.1
              rw [hk, he] at hbound
              omega
            · exact hplus.1
          left
          refine ⟨hk, hsign, ?_⟩
          rw [hk, hsign] at hbound
          omega
        · have hk' : quaternionicChamberDegrees (galleryChamber i.castSucc) lam 0 = 1 := by
            have hsmall := hEndInducingSmall hEnd
            omega
          have hsign := hEndInducingMinus hEnd hk'
          right
          refine ⟨hk', hsign, ?_⟩
          rw [hk', hsign] at hbound
          omega
      have hEndPositiveHighestEmbedding (a : QuaternionicOrdinaryChamber s)
          (T : LieSubmodule ℂ (endTensorLocalLie a)
            ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ))) :
          let R := (LieModule.toEnd ℂ (endTensorLocalLie a) T).comp
            (endTensorLocalEquiv a).toLieHom
          let P := R.comp ((LieHom.inl ℂ
            (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
            (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp endPositiveStandardEquiv.toLieHom)
          ∀ u : T, u ≠ 0 →
            (∀ H : minusculeCartan (I := Fin (m + 1)), P H.val u =
              minusculeSignedWeight (.inl (0 : Fin (m + 1))) H • u) →
            (∀ X : minusculePositiveAlgebra m, P X.val u = 0) →
            ∃ j : (Fin (m + 1) ⊕ Fin (m + 1) → ℂ) →ₗ[ℂ] T,
              Function.Injective j ∧ j (Pi.single (.inl 0) 1) = u ∧
              ∀ (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) v,
                j (X.val.mulVec v) = P X (j v) := by
        intro R P u hu hcartan hnil
        let g := LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ
        let U := (Fin (m + 1) ⊕ Fin (m + 1) → ℂ)
        letI : LieRingModule g T := LieRingModule.compLieHom T P
        letI : LieModule ℂ g T := LieModule.compLieHom T P
        letI : LieRingModule g U := LieRingModule.compLieHom U minusculeDefiningLieHom
        letI : LieModule ℂ g U := LieModule.compLieHom U minusculeDefiningLieHom
        letI : Module.Finite ℂ T := Module.Finite.of_injective T.incl.toLinearMap Subtype.val_injective
        let v : U := Pi.single (.inl 0) 1
        let S := LieSubmodule.lieSpan ℂ g {v}
        let N := LieSubmodule.lieSpan ℂ g {u}
        let vS : S := ⟨v, LieSubmodule.subset_lieSpan (Set.mem_singleton _)⟩
        let uN : N := ⟨u, LieSubmodule.subset_lieSpan (Set.mem_singleton _)⟩
        have hv : IsHighestWeightVector (minusculeCartan (I := Fin (m + 1)))
            (minusculePositiveAlgebra m) (minusculeSignedWeight (.inl (0 : Fin (m + 1)))) v :=
          minusculeDefining_first_highest m
        have hu' : IsHighestWeightVector (minusculeCartan (I := Fin (m + 1)))
            (minusculePositiveAlgebra m) (minusculeSignedWeight (.inl (0 : Fin (m + 1)))) u := by
          refine ⟨hu, (LieModule.mem_weightSpace _ _).mpr hcartan, ?_⟩
          intro X hX
          exact hnil ⟨X, hX⟩
        letI : LieModule.IsIrreducible ℂ g S := isIrreducible_lieSpan_symplectic_highest _ v hv
        letI : LieModule.IsIrreducible ℂ g N := isIrreducible_lieSpan_symplectic_highest _ u hu'
        have hvS := highestWeightVector_of_injective_lieHom _ _ _ S.incl
          (fun _ _ he ↦ Subtype.ext he) vS hv
        have huN := highestWeightVector_of_injective_lieHom _ _ _ N.incl
          (fun _ _ he ↦ Subtype.ext he) uN hu'
        obtain ⟨_, _, H, _, _, hregular, hpositive⟩ := exists_minusculePositiveAlgebra m
        have hvRoot : IsHighestWeightVector (minusculeCartan (I := Fin (m + 1)))
            (positiveRootSubalgebra (minusculeCartan (I := Fin (m + 1))) H)
            (minusculeSignedWeight (.inl (0 : Fin (m + 1)))) vS := hpositive ▸ hvS
        have huRoot : IsHighestWeightVector (minusculeCartan (I := Fin (m + 1)))
            (positiveRootSubalgebra (minusculeCartan (I := Fin (m + 1))) H)
            (minusculeSignedWeight (.inl (0 : Fin (m + 1)))) uN := hpositive ▸ huN
        obtain ⟨e, he⟩ := exists_lieModuleEquiv_of_same_root_highestWeight
          (minusculeCartan (I := Fin (m + 1))) H hregular _ vS uN hvRoot huRoot
        have hStop : S = ⊤ := minusculeDefining_lieSpan_basis_eq_top (0 : Fin (m + 1))
        let J : U →ₗ⁅ℂ,g⁆ T :=
          (N.incl.comp e.toLieModuleHom).comp
            { toLinearMap :=
                { toFun := fun z ↦ ⟨z, by rw [hStop]; trivial⟩
                  map_add' := fun _ _ ↦ rfl
                  map_smul' := fun _ _ ↦ rfl }
              map_lie' := fun {_ _} ↦ rfl }
        refine ⟨J.toLinearMap, ?_, ?_, fun X z ↦ J.map_lie X z⟩
        · intro x y hxy
          have heq := e.injective (Subtype.ext hxy)
          exact congrArg Subtype.val heq
        · exact congrArg Subtype.val he
      have hEndPositiveEmbeddingNegative (a : QuaternionicOrdinaryChamber s)
          (T : LieSubmodule ℂ (endTensorLocalLie a)
            ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ))) :
          let R := (LieModule.toEnd ℂ (endTensorLocalLie a) T).comp
            (endTensorLocalEquiv a).toLieHom
          let P := R.comp ((LieHom.inl ℂ
            (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
            (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp endPositiveStandardEquiv.toLieHom)
          let Q := R.comp (LieHom.inr ℂ
            (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
            (LieAlgebra.Symplectic.sp (Fin 1) ℂ))
          ∀ (j : (Fin (m + 1) ⊕ Fin (m + 1) → ℂ) →ₗ[ℂ] T),
            (∀ (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) v,
              j (X.val.mulVec v) = P X (j v)) →
            ∀ (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) (c : ℂ),
              Q Y (j (Pi.single (.inl 0) 1)) = c • j (Pi.single (.inl 0) 1) →
              ∀ v, Q Y (j v) = c • j v := by
        intro R P Q
        exact hScalarOnDefining P Q (hEndModelActionsCommute a T)
      set_option synthInstance.maxHeartbeats 100000 in
      have hActualEndPositiveEmbedding (hEnd : wallU = wallV) :
          let T := (hActualEndDetectedConstituent hEnd).choose
          let R := (LieModule.toEnd ℂ (endTensorLocalLie (galleryChamber i.castSucc)) T).comp
            (endTensorLocalEquiv (galleryChamber i.castSucc)).toLieHom
          let P := R.comp ((LieHom.inl ℂ
            (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
            (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp endPositiveStandardEquiv.toLieHom)
          let Q := R.comp (LieHom.inr ℂ
            (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
            (LieAlgebra.Symplectic.sp (Fin 1) ℂ))
          ∃ (r : ℕ) (u : T)
            (j : (Fin (m + 1) ⊕ Fin (m + 1) → ℂ) →ₗ[ℂ] T),
            u ≠ 0 ∧ Function.Injective j ∧ j (Pi.single (.inl 0) 1) = u ∧
            (∀ (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) v,
              j (X.val.mulVec v) = P X (j v)) ∧
            (∀ (H : minusculeCartan (I := Fin 1)) v,
              Q H.val (j v) = minusculeRowWeight (fun _ : Fin 1 ↦ (r : ℂ)) H • j v) ∧
            (∀ (X : minusculePositiveAlgebra 0) v, Q X.val (j v) = 0) ∧
            detectingTensorAction (endLocalTotalPair (galleryChamber i.castSucc)) u.val =
              ((1 + r : ℕ) : ℂ) • u.val ∧
            detectingTensorAction (endComplementPair (galleryChamber i.castSucc)) u.val =
              ((∑ j ∈ Finset.univ.erase ((galleryChamber i.castSucc).1.symm (0 : Fin s)),
                lam j : ℕ) : ℂ) • u.val ∧
            (r : ℤ) ≤ (quaternionicChamberDegrees (galleryChamber i.castSucc) lam 0 : ℤ) +
              minusculeShiftDegree σ ∧
            ((quaternionicChamberDegrees (galleryChamber i.castSucc) lam 0 = 0 ∧
                minusculeShiftDegree σ = 1 ∧ r ≤ 1) ∨
              (quaternionicChamberDegrees (galleryChamber i.castSucc) lam 0 = 1 ∧
                minusculeShiftDegree σ = -1 ∧ r = 0)) := by
        intro T R P Q
        refine (hActualEndJointDegreeBound hEnd).elim fun r hdata0 ↦ ?_
        refine (hdata0).elim fun u hdata1 ↦ ?_
        have hu := hdata1.1
        have hp := hdata1.2.1
        have hpnil := hdata1.2.2.1
        have hn := hdata1.2.2.2.1
        have hnnil := hdata1.2.2.2.2.1
        have hlocal := hdata1.2.2.2.2.2.1
        have hrest := hdata1.2.2.2.2.2.2.1
        have hbound := hdata1.2.2.2.2.2.2.2.1
        have hcases := hdata1.2.2.2.2.2.2.2.2
        obtain ⟨j, hj, hju, hjP⟩ := hEndPositiveHighestEmbedding
          (galleryChamber i.castSucc) T u hu hp hpnil
        refine ⟨r, u, j, hu, hj, hju, hjP, ?_, ?_, hlocal, hrest, hbound, hcases⟩
        · intro H
          apply hEndPositiveEmbeddingNegative (galleryChamber i.castSucc) T j hjP H.val
          simpa only [hju] using hn H
        · intro X v
          have hzero : Q X.val (j (Pi.single (.inl 0) 1)) = (0 : ℂ) • j (Pi.single (.inl 0) 1) :=
            ((congrArg (Q X.val) hju).trans (hnnil X)).trans (zero_smul ℂ (j (Pi.single (.inl 0) 1))).symm
          exact (hEndPositiveEmbeddingNegative (galleryChamber i.castSucc) T j hjP X.val 0
            hzero v).trans (zero_smul ℂ (j v))
      let endPositiveHom (a : QuaternionicOrdinaryChamber s)
          (T : LieSubmodule ℂ (endTensorLocalLie a)
            ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ))) :
          Submodule ℂ ((Fin (m + 1) ⊕ Fin (m + 1) → ℂ) →ₗ[ℂ] T) := by
        let R := (LieModule.toEnd ℂ (endTensorLocalLie a) T).comp
          (endTensorLocalEquiv a).toLieHom
        let P := R.comp ((LieHom.inl ℂ
          (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
          (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp endPositiveStandardEquiv.toLieHom)
        exact symplecticDefiningHomSpace P
      set_option synthInstance.maxHeartbeats 300000 in
      set_option backward.isDefEq.respectTransparency false in
      set_option backward.isDefEq.respectTransparency.types false in
      letI endPositiveHomGroup (a : QuaternionicOrdinaryChamber s)
          (T : LieSubmodule ℂ (endTensorLocalLie a)
            ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ))) :
          AddCommGroup (endPositiveHom a T) :=
        Submodule.addCommGroup (R := ℂ)
          (M := (Fin (m + 1) ⊕ Fin (m + 1) → ℂ) →ₗ[ℂ] T) (endPositiveHom a T)
      set_option synthInstance.maxHeartbeats 100000 in
      let endPositiveHomNegativeAction (a : QuaternionicOrdinaryChamber s)
          (T : LieSubmodule ℂ (endTensorLocalLie a)
            ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ))) :=
        let R := (LieModule.toEnd ℂ (endTensorLocalLie a) T).comp
          (endTensorLocalEquiv a).toLieHom
        let P := R.comp ((LieHom.inl ℂ
          (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
          (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp endPositiveStandardEquiv.toLieHom)
        let Q := R.comp (LieHom.inr ℂ
          (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
          (LieAlgebra.Symplectic.sp (Fin 1) ℂ))
        symplecticDefiningHomAction P Q (hEndModelActionsCommute a T)
      set_option synthInstance.maxHeartbeats 300000 in
      have hActualEndMultiplicityHighest (hEnd : wallU = wallV) :
          let T := (hActualEndDetectedConstituent hEnd).choose
          let H := endPositiveHom (galleryChamber i.castSucc) T
          let d := endPositiveHomNegativeAction (galleryChamber i.castSucc) T
          letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin 1) ℂ) H :=
            LieRingModule.compLieHom H d
          letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin 1) ℂ) H :=
            LieModule.compLieHom H d
          ∃ (r : ℕ) (j : H), j ≠ 0 ∧
            IsHighestWeightVector (minusculeCartan (I := Fin 1))
              (minusculePositiveAlgebra 0)
              (minusculeRowWeight (fun _ : Fin 1 ↦ (r : ℂ))) j ∧
            LieModule.IsIrreducible ℂ (LieAlgebra.Symplectic.sp (Fin 1) ℂ)
              (LieSubmodule.lieSpan ℂ (LieAlgebra.Symplectic.sp (Fin 1) ℂ) {j}) ∧
            (r : ℤ) ≤ (quaternionicChamberDegrees (galleryChamber i.castSucc) lam 0 : ℤ) +
              minusculeShiftDegree σ := by
        intro T H d
        letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin 1) ℂ) H :=
          LieRingModule.compLieHom H d
        letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin 1) ℂ) H :=
          LieModule.compLieHom H d
        letI : Module.Finite ℂ T := Module.Finite.of_injective T.incl.toLinearMap Subtype.val_injective
        letI : Module.Finite ℂ H := Module.Finite.of_injective
          (endPositiveHom (galleryChamber i.castSucc) T).subtype Subtype.val_injective
        refine (hActualEndPositiveEmbedding hEnd).elim fun r hr ↦ ?_
        refine hr.elim fun u huj ↦ ?_
        refine huj.elim fun j hj ↦ ?_
        have hu := hj.1
        have hju := hj.2.2.1
        have hjP := hj.2.2.2.1
        have hjH := hj.2.2.2.2.1
        have hjE := hj.2.2.2.2.2.1
        have hbound := hj.2.2.2.2.2.2.2.2.1
        let jH : H := ⟨j, hjP⟩
        have hjne : jH ≠ 0 := by
          intro hz
          have he := congrArg (fun f : H ↦ f.val (Pi.single (.inl 0) 1)) hz
          change j (Pi.single (.inl 0) 1) = 0 at he
          exact hu (hju.symm.trans he)
        have hhighest : IsHighestWeightVector (minusculeCartan (I := Fin 1))
            (minusculePositiveAlgebra 0)
            (minusculeRowWeight (fun _ : Fin 1 ↦ (r : ℂ))) jH := by
          refine ⟨hjne, (LieModule.mem_weightSpace _ _).mpr ?_, ?_⟩
          · intro Y
            apply Subtype.ext
            refine LinearMap.ext fun v ↦ ?_
            exact hjH Y v
          · intro X hX
            apply Subtype.ext
            refine LinearMap.ext fun v ↦ ?_
            exact hjE ⟨X, hX⟩ v
        exact ⟨r, jH, hjne, hhighest,
          isIrreducible_lieSpan_symplectic_highest _ jH hhighest, hbound⟩
      set_option synthInstance.maxHeartbeats 300000 in
      have hActualEndDefiningSymmetricQuotient (hEnd : wallU = wallV) :
          let a := galleryChamber i.castSucc
          let T := (hActualEndDetectedConstituent hEnd).choose
          let R := (LieModule.toEnd ℂ (endTensorLocalLie a) T).comp
            (endTensorLocalEquiv a).toLieHom
          let P := R.comp ((LieHom.inl ℂ
            (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
            (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp endPositiveStandardEquiv.toLieHom)
          let Q := R.comp (LieHom.inr ℂ
            (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
            (LieAlgebra.Symplectic.sp (Fin 1) ℂ))
          ∃ (r : ℕ)
            (J : ((Fin (m + 1) ⊕ Fin (m + 1) → ℂ) ⊗[ℂ] Sym[ℂ]^r (ℂ × ℂ)) →ₗ[ℂ] T),
            Function.Surjective J ∧
            (∀ (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) w,
              J (TensorProduct.map (minusculeDefiningLieHom X) LinearMap.id w) = P X (J w)) ∧
            (∀ (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) w,
              J (TensorProduct.map LinearMap.id
                (quaternionicCompactMatrixAction 1 (quaternionicCompactLineSymmetric r) Y) w) =
                  Q Y (J w)) ∧
            ((endTensorFrobeniusMap a kernelMap).comp T.incl.toLinearMap).comp J ≠ 0 ∧
            (r : ℤ) ≤ (quaternionicChamberDegrees a lam 0 : ℤ) + minusculeShiftDegree σ := by
        intro a T R P Q
        let g := LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ
        let h := LieAlgebra.Symplectic.sp (Fin 1) ℂ
        let U := (Fin (m + 1) ⊕ Fin (m + 1) → ℂ)
        let H := endPositiveHom a T
        let d := endPositiveHomNegativeAction a T
        letI : LieRingModule h H := LieRingModule.compLieHom H d
        letI : LieModule ℂ h H := LieModule.compLieHom H d
        letI : Module.Finite ℂ T := Module.Finite.of_injective T.incl.toLinearMap Subtype.val_injective
        letI : Module.Finite ℂ H := Module.Finite.of_injective
          (endPositiveHom a T).subtype Subtype.val_injective
        refine (hActualEndMultiplicityHighest hEnd).elim fun r hdata0 ↦ ?_
        refine (hdata0).elim fun j hdata1 ↦ ?_
        have hj := hdata1.1
        have hhighest := hdata1.2.1
        have hirr := hdata1.2.2.1
        have hbound := hdata1.2.2.2
        let M := LieSubmodule.lieSpan ℂ h {j}
        let jM : M := ⟨j, LieSubmodule.subset_lieSpan (Set.mem_singleton _)⟩
        let f : M →ₗ[ℂ] U →ₗ[ℂ] T :=
          (endPositiveHom a T).subtype.comp M.incl.toLinearMap
        let E : U ⊗[ℂ] M →ₗ[ℂ] T := tensorEvaluation f
        have hEP (X : g) (w : U ⊗[ℂ] M) :
            E (TensorProduct.map (minusculeDefiningLieHom X) LinearMap.id w) = P X (E w) :=
          symplecticDefiningHom_evaluation_left (P := P) (Q := Q) (hEndModelActionsCommute a T) X M w
        have hEQ (Y : h) (w : U ⊗[ℂ] M) :
            E (TensorProduct.map LinearMap.id (LieModule.toEnd ℂ h M Y) w) = Q Y (E w) :=
          symplecticDefiningHom_evaluation_right (P := P) (Q := Q) (hEndModelActionsCommute a T) Y M w
        let L := LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ × h
        letI : LieRingModule L T := LieRingModule.compLieHom T R
        letI : LieModule ℂ L T := LieModule.compLieHom T R
        letI : LieModule.IsIrreducible ℂ L T := hEndDetectedProductIrreducibility a T
          (hActualEndDetectedConstituent hEnd).choose_spec.2.1
        have hsplit (X : L) : R X = P (endPositiveStandardEquiv.symm X.1) + Q X.2 := by
          have he : X = (endPositiveStandardEquiv (endPositiveStandardEquiv.symm X.1), (0 : h)) +
              ((0 : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ), X.2) := by
            rw [LieEquiv.apply_symm_apply]
            exact Prod.ext (add_zero _).symm (zero_add _).symm
          exact (congrArg R he).trans (map_add R _ _)
        have hsome : ∃ v : U, j.val v ≠ 0 := by
          by_contra hn
          push_neg at hn
          exact hj (Subtype.ext (LinearMap.ext fun v ↦ hn v))
        refine hsome.elim fun v hv ↦ ?_
        have hsurj : Function.Surjective E := by
          refine surjective_of_stable_range_of_irreducible (𝔩 := L) E (v ⊗ₜ[ℂ] jM) hv fun X w ↦ ?_
          refine ⟨TensorProduct.map
              (minusculeDefiningLieHom (endPositiveStandardEquiv.symm X.1)) LinearMap.id w +
            TensorProduct.map LinearMap.id (LieModule.toEnd ℂ h M X.2) w, ?_⟩
          exact (map_add E _ _).trans ((congrArg₂ (· + ·)
            (hEP (endPositiveStandardEquiv.symm X.1) w) (hEQ X.2 w)).trans
              (LinearMap.congr_fun (hsplit X).symm (E w)))
        letI : Module.Finite ℂ M := Module.Finite.of_injective M.incl.toLinearMap Subtype.val_injective
        letI : LieModule.IsIrreducible ℂ h M := hirr
        have hjM : IsHighestWeightVector (minusculeCartan (I := Fin 1))
            (minusculePositiveAlgebra 0)
            (minusculeRowWeight (fun _ : Fin 1 ↦ (r : ℂ))) jM :=
          highestWeightVector_of_injective_lieHom _ _ _ M.incl
            (fun _ _ he ↦ Subtype.ext he) jM hhighest
        refine (symplecticRankOne_symmetricPowerEquiv r jM hjM).elim fun e he ↦ ?_
        let eTensor := TensorProduct.congr (LinearEquiv.refl ℂ U) e
        let J := E.comp eTensor.toLinearMap
        have hJ : Function.Surjective J := hsurj.comp eTensor.surjective
        have hpositive (X : g) (w : U ⊗[ℂ] Sym[ℂ]^r (ℂ × ℂ)) :
            J (TensorProduct.map (minusculeDefiningLieHom X) LinearMap.id w) = P X (J w) := by
          exact tensorEquivariance_comp_congr E e (minusculeDefiningLieHom X)
            LinearMap.id LinearMap.id (P X) (fun _ ↦ rfl) (hEP X) w
        have hnegative (Y : h) (w : U ⊗[ℂ] Sym[ℂ]^r (ℂ × ℂ)) :
            J (TensorProduct.map LinearMap.id
              (quaternionicCompactMatrixAction 1 (quaternionicCompactLineSymmetric r) Y) w) =
                Q Y (J w) := by
          exact tensorEquivariance_comp_congr E e LinearMap.id
            (quaternionicCompactMatrixAction 1 (quaternionicCompactLineSymmetric r) Y)
            (LieModule.toEnd ℂ h M Y) (Q Y) (he Y) (hEQ Y) w
        have hnonzero : ((endTensorFrobeniusMap a kernelMap).comp T.incl.toLinearMap).comp J ≠ 0 := by
          intro hzero
          apply (hActualEndDetectedConstituent hEnd).choose_spec.2.2
          refine LinearMap.ext fun v ↦ ?_
          refine (hJ v).elim fun w hw ↦ ?_
          exact (congrArg ((endTensorFrobeniusMap a kernelMap).comp T.incl.toLinearMap)
            hw.symm).trans (LinearMap.congr_fun hzero w)
        exact ⟨r, J, hJ, hpositive, hnegative, hnonzero, hbound⟩
      have hActualEndPairedFrobenius (hEnd : wallU = wallV) :
          let a := galleryChamber i.castSucc
          let T := (hActualEndDetectedConstituent hEnd).choose
          let R := (LieModule.toEnd ℂ (endTensorLocalLie a) T).comp
            (endTensorLocalEquiv a).toLieHom
          let P := R.comp ((LieHom.inl ℂ
            (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
            (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp endPositiveStandardEquiv.toLieHom)
          let Q := R.comp (LieHom.inr ℂ
            (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
            (LieAlgebra.Symplectic.sp (Fin 1) ℂ))
          ∃ (r : ℕ)
            (J : ((Fin (m + 1) ⊕ Fin (m + 1) → ℂ) ⊗[ℂ] Sym[ℂ]^r (ℂ × ℂ)) →ₗ[ℂ] T),
            Function.Surjective J ∧
            (∀ (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) w,
              J (TensorProduct.map (minusculeDefiningLieHom X) LinearMap.id w) = P X (J w)) ∧
            (∀ (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) w,
              J (TensorProduct.map LinearMap.id
                (quaternionicCompactMatrixAction 1 (quaternionicCompactLineSymmetric r) Y) w) =
                  Q Y (J w)) ∧
            (((endTensorFrobeniusMap a kernelMap).comp T.incl.toLinearMap).comp J).comp
              (TensorProduct.map endDefiningLine LinearMap.id) ≠ 0 ∧
            (let fline := (((endTensorFrobeniusMap a kernelMap).comp T.incl.toLinearMap).comp J).comp
              (TensorProduct.map endDefiningLine LinearMap.id)
             ∀ (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) z,
               fline (TensorProduct.map (quaternionicCompactLineDefiningLieAction X) LinearMap.id z +
                 TensorProduct.map LinearMap.id (quaternionicCompactLineSymmetricLieAction r X) z) =
                 quaternionicCompactLineSymmetricLieAction (quaternionicChamberDegrees a lam 0) X
                   (fline z)) ∧
            (r : ℤ) ≤ (quaternionicChamberDegrees a lam 0 : ℤ) + minusculeShiftDegree σ := by
        intro a T R P Q
        refine (hActualEndDefiningSymmetricQuotient hEnd).elim fun r hdata0 ↦ ?_
        refine (hdata0).elim fun J hdata1 ↦ ?_
        have hJ := hdata1.1
        have hpositive := hdata1.2.1
        have hnegative := hdata1.2.2.1
        have hnonzero := hdata1.2.2.2.1
        have hbound := hdata1.2.2.2.2
        let φ := ((endTensorFrobeniusMap a kernelMap).comp T.incl.toLinearMap).comp J
        have hresidual (j : Fin m) w :
            φ (TensorProduct.map
              (minusculeDefiningLieHom (minusculeDiagonal (Pi.single j.succ (1 : ℂ))).val)
                LinearMap.id w) = 0 := by
          let X := (minusculeDiagonal (Pi.single j.succ (1 : ℂ))).val
          exact (congrArg (fun u : T ↦ endTensorFrobeniusMap a kernelMap u.val)
            (hpositive X w)).trans ((congrArg (endTensorFrobeniusMap a kernelMap)
              (hEndLocalActionOriginal a T (endPositiveStandardEquiv X, 0) (J w))).trans
                (hEndFrobeniusResidualCartan a kernelMap j (J w).val))
        let fline := φ.comp (TensorProduct.map endDefiningLine LinearMap.id)
        have hJfull (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ)
            (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ)
            (w : (Fin (m + 1) ⊕ Fin (m + 1) → ℂ) ⊗[ℂ] Sym[ℂ]^r (ℂ × ℂ)) :
            (J (TensorProduct.map (minusculeDefiningLieHom X) LinearMap.id w +
              TensorProduct.map LinearMap.id
                (quaternionicCompactMatrixAction 1 (quaternionicCompactLineSymmetric r) Y) w)).val =
              detectingTensorAction (endTensorLocalHom a (endPositiveStandardEquiv X, Y)) (J w).val := by
          have he : (endPositiveStandardEquiv X, Y) =
              (endPositiveStandardEquiv X, (0 : LieAlgebra.Symplectic.sp (Fin 1) ℂ)) +
              ((0 : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ), Y) :=
            Prod.ext (add_zero _).symm (zero_add _).symm
          have hsplit : R (endPositiveStandardEquiv X, Y) = P X + Q Y :=
            (congrArg R he).trans (map_add R _ _)
          have h : J (TensorProduct.map (minusculeDefiningLieHom X) LinearMap.id w +
              TensorProduct.map LinearMap.id
                (quaternionicCompactMatrixAction 1 (quaternionicCompactLineSymmetric r) Y) w) =
              R (endPositiveStandardEquiv X, Y) (J w) := by
            exact (map_add J _ _).trans ((congrArg₂ (· + ·)
              (hpositive X w) (hnegative Y w)).trans
                (LinearMap.congr_fun hsplit.symm (J w)))
          exact (congrArg Subtype.val h).trans
            (hEndLocalActionOriginal a T (endPositiveStandardEquiv X, Y) (J w))
        have hline (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) z :
            fline (TensorProduct.map (quaternionicCompactLineDefiningLieAction X) LinearMap.id z +
              TensorProduct.map LinearMap.id (quaternionicCompactLineSymmetricLieAction r X) z) =
              quaternionicCompactLineSymmetricLieAction (quaternionicChamberDegrees a lam 0) X
                (fline z) := by
          have he : fline.comp
              (TensorProduct.map (quaternionicCompactLineDefiningLieAction X) LinearMap.id +
                TensorProduct.map LinearMap.id (quaternionicCompactLineSymmetricLieAction r X)) =
              (quaternionicCompactLineSymmetricLieAction (quaternionicChamberDegrees a lam 0) X).comp
                fline := by
            apply TensorProduct.ext'
            intro v w
            let t₀ := endDefiningLine v ⊗ₜ[ℂ] w
            have h₁ := congrArg
              (fun y ↦ (J (y ⊗ₜ[ℂ] w + endDefiningLine v ⊗ₜ[ℂ]
                quaternionicCompactLineSymmetricLieAction r X w)).val)
              (hEndDefiningLineAction X v)
            have h₂ := hJfull (minusculeLineLieHom (0 : Fin (m + 1)) X)
              (minusculeLineLieHom (0 : Fin 1) X) t₀
            have h₃ := congrArg (fun D ↦ detectingTensorAction D (J t₀).val)
              (hEndLocalPairedLine a X)
            exact (congrArg (endTensorFrobeniusMap a kernelMap)
              (h₁.trans (h₂.trans h₃))).trans (hEndTensorFrobeniusLine a kernelMap X (J t₀).val)
          exact LinearMap.congr_fun he z
        exact ⟨r, J, hJ, hpositive, hnegative,
          hEndFirstLineDetects φ hnonzero hresidual, hline, hbound⟩
      have hEndSmallFrobeniusTypes (hEnd : wallU = wallV) (r : ℕ)
          (hdegree : (r : ℤ) ≤
            (quaternionicChamberDegrees (galleryChamber i.castSucc) lam 0 : ℤ) +
              minusculeShiftDegree σ)
          (f : ((ℂ × ℂ) ⊗[ℂ] Sym[ℂ]^r (ℂ × ℂ)) →ₗ[ℂ]
            Sym[ℂ]^(quaternionicChamberDegrees (galleryChamber i.castSucc) lam 0) (ℂ × ℂ))
          (hf : f ≠ 0)
          (hline : ∀ (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) v,
            f (TensorProduct.map (quaternionicCompactLineDefiningLieAction X) LinearMap.id v +
              TensorProduct.map LinearMap.id (quaternionicCompactLineSymmetricLieAction r X) v) =
              quaternionicCompactLineSymmetricLieAction
                (quaternionicChamberDegrees (galleryChamber i.castSucc) lam 0) X (f v)) :
          (quaternionicChamberDegrees (galleryChamber i.castSucc) lam 0 = 0 ∧
            minusculeShiftDegree σ = 1 ∧ r = 1) ∨
            (quaternionicChamberDegrees (galleryChamber i.castSucc) lam 0 = 1 ∧ r = 0) := by
        let k := quaternionicChamberDegrees (galleryChamber i.castSucc) lam 0
        let a := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
        letI : LieRingModule a (ℂ × ℂ) :=
          LieRingModule.compLieHom _ quaternionicCompactLineDefiningLieAction
        letI : LieModule ℂ a (ℂ × ℂ) :=
          LieModule.compLieHom _ quaternionicCompactLineDefiningLieAction
        letI endSymmetricRing (d : ℕ) : LieRingModule a (Sym[ℂ]^d (ℂ × ℂ)) :=
          LieRingModule.compLieHom _ (quaternionicCompactLineSymmetricLieAction d)
        letI endSymmetricModule (d : ℕ) : LieModule ℂ a (Sym[ℂ]^d (ℂ × ℂ)) :=
          LieModule.compLieHom _ (quaternionicCompactLineSymmetricLieAction d)
        let φ : ((ℂ × ℂ) ⊗[ℂ] Sym[ℂ]^r (ℂ × ℂ)) →ₗ⁅ℂ,a⁆ Sym[ℂ]^k (ℂ × ℂ) :=
          { f with map_lie' := fun {X v} ↦ hline X v }
        have hφ : φ ≠ 0 := by
          intro hzero
          exact hf (congrArg LieModuleHom.toLinearMap hzero)
        apply quaternionicCompactLineEnd_additional_types r k (minusculeShiftDegree σ)
          (hEndInducingSmall hEnd) (by cases σ <;> simp [minusculeShiftDegree])
          (fun hk ↦ hEndInducingMinus hEnd hk)
          hdegree φ hφ
      let endDetectedPositiveMap (r : ℕ)
          (T : LieSubmodule ℂ (endTensorLocalLie (galleryChamber i.castSucc))
            ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)))
          (J : ((Fin (m + 1) ⊕ Fin (m + 1) → ℂ) ⊗[ℂ] Sym[ℂ]^r (ℂ × ℂ)) →ₗ[ℂ] T)
          (z : Sym[ℂ]^r (ℂ × ℂ)) : endPositiveDefining →ₗ[ℂ] (chamberFamily t.val (galleryChamber i.castSucc)).V :=
        (kernelMap.toLinearMap.comp (chamberUntwistedTensorVector (galleryChamber i.castSucc))).comp
          (T.incl.toLinearMap.comp (J.comp
            (((TensorProduct.mk ℂ _ _).flip z).comp endPositiveToStandard.toLinearMap)))
      have hEndDifferences {V W : Type} [AddCommGroup V] [Module ℂ V]
          [AddCommGroup W] [Module ℂ W] (r : ℕ) (z : Sym[ℂ]^r (ℂ × ℂ))
          (A : (ℂ ⊗[ℝ] quaternionicSymplecticRealLie
            (signaturePlaneSign (Fin (1 + m)) (Fin 1))) →ₗ⁅ℂ⁆ Module.End ℂ V)
          (Ev : V →ₗ[ℂ] W) (b : Sym[ℂ]^r (ℂ × ℂ) → endPositiveDefining →ₗ[ℂ] V)
          (φ : ((ℂ × ℂ) ⊗[ℂ] Sym[ℂ]^r (ℂ × ℂ)) →ₗ[ℂ] W)
          (endWeight : ℂ)
          (hEvalE : ∀ y, Ev (b y (endPositiveE 0)) = φ (((1, 0) : ℂ × ℂ) ⊗ₜ[ℂ] y))
          (hEvalF : ∀ y, Ev (b y (endPositiveF 0)) = φ (((0, 1) : ℂ × ℂ) ⊗ₜ[ℂ] y))
          (hSpectral : ∀ (t₀ : ℝ), 0 < t₀ → ∀ Y,
            ⁅endSplit, ⁅endSplit, Y⁆⁆ = (t₀ : ℂ) ^ 2 • Y → ∀ w,
            (t₀ : ℂ) • Ev (A Y w) + Ev (A ⁅endSplit, Y⁆ w) = 0)
          (hCompact : ∀ (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
            (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) (w : endPositiveDefining),
            A (endCompactProductInclusion (X, Y)) (b z w) =
              b z (minusculeDefiningLieHom X w) +
              b (quaternionicCompactMatrixAction 1 (quaternionicCompactLineSymmetric r)
                (exchangeSignLieEquiv (Fin 1) Y) z) w)
          (hbzero : ∀ w, b 0 w = 0)
          (hSplit : Ev (A endSplit (b z (endPositiveE 0))) =
            endWeight • φ (((1, 0) : ℂ × ℂ) ⊗ₜ[ℂ] z)) :
          let u : ℂ × ℂ := (1, 0)
          let v : ℂ × ℂ := (0, 1)
          let p := φ (u ⊗ₜ[ℂ] z)
          let q := φ (v ⊗ₜ[ℂ] quaternionicCompactLineSymmetricLieAction r
            (TauCeti.slFinTwoBasis ℂ 0) z)
          let d := φ (u ⊗ₜ[ℂ] quaternionicCompactLineSymmetricLieAction r
            (TauCeti.slFinTwoBasis ℂ 2) z)
          let YE (j : Fin (1 + m)) := endNoncompactSlice endNegativeE (endPositiveE j)
          let YF (j : Fin (1 + m)) := endNoncompactSlice endNegativeE (endPositiveF j)
          let fE (j : Fin (1 + m)) := b z (endPositiveE j)
          let fF (j : Fin (1 + m)) := b z (endPositiveF j)
          let term (j : Fin (1 + m)) := Ev (A (YE j) (fF j)) - Ev (A (YF j) (fE j))
          (∀ j, j ≠ 0 → term j = (2 : ℂ) • p) ∧
          term 0 = ((3 - endWeight) / 2) • p - (1 / 2 : ℂ) • q - (1 / 2 : ℂ) • d := by
        intro u v p q d YE YF fE fF term
        have hResidual (j : Fin (1 + m)) (hj : j ≠ 0) : term j = (2 : ℂ) • p := by
          have he := hSpectral 1 (by norm_num) (YE j)
            (by simpa only [Complex.ofReal_one, one_pow, one_smul] using hEndSplitSquareEResidual j hj)
            (fF j)
          have hf := hSpectral 1 (by norm_num) (YF j)
            (by simpa only [Complex.ofReal_one, one_pow, one_smul] using hEndSplitSquareFResidual j hj)
            (fE j)
          change (1 : ℂ) • Ev (A (YE j) (fF j)) + Ev (A ⁅endSplit, YE j⁆ (fF j)) = 0 at he
          change (1 : ℂ) • Ev (A (YF j) (fE j)) + Ev (A ⁅endSplit, YF j⁆ (fE j)) = 0 at hf
          have hE := hEndSplitBracketE j
          have hF := hEndSplitBracketF j
          change ⁅endSplit, YE j⁆ = _ at hE
          change ⁅endSplit, YF j⁆ = _ at hF
          dsimp only [fE, fF] at he hf
          rw [hE, if_neg hj, hCompact, hEndUpperFk, if_neg hj] at he
          rw [hF, if_neg hj, hCompact, hEndDiagonalEk] at hf
          simp only [one_smul, map_zero, LinearMap.zero_apply, hbzero, add_zero, hEvalE] at he hf
          have hneg : Ev (b z (-endPositiveE 0)) = -p :=
            (map_neg (Ev.comp (b z)) (endPositiveE 0)).trans (congrArg Neg.neg (hEvalE z))
          rw [hneg] at he
          change Ev (A (YF j) (fE j)) + p = 0 at hf
          exact quaternionicEnd_residual_difference p _ _ he hf
        have hFirst : term 0 = ((3 - endWeight) / 2) • p - (1 / 2 : ℂ) • q - (1 / 2 : ℂ) • d := by
          have he := hSpectral 2 (by norm_num) (YE 0)
            (by simpa only [Complex.ofReal_ofNat] using hEndSplitSquareEFirst) (fF 0)
          have hf := hSpectral 2 (by norm_num) endFirstFTraceFree
            (by simpa only [Complex.ofReal_ofNat] using hEndSplitSquareFFirst) (fE 0)
          have hE := hEndSplitBracketE (0 : Fin (1 + m))
          change ⁅endSplit, YE 0⁆ = _ at hE
          dsimp only [fE, fF] at he hf
          rw [hE, if_pos rfl, hCompact, hEndUpperFk, if_pos rfl, hEndNegativeSignRaising] at he
          rw [hEndFirstFTraceFreeBracket, hCompact, hEndDiagonalEk, hEndNegativeSignCartan,
            map_neg, LinearMap.neg_apply] at hf
          change (2 : ℂ) • Ev (A (YE 0) (fF 0)) +
            Ev (b z (-(endPositiveE 0 + endPositiveE 0)) +
              b (quaternionicCompactLineSymmetricLieAction r (TauCeti.slFinTwoBasis ℂ 0) z)
                (endPositiveF 0)) = 0 at he
          have hTrace : Ev (A endFirstFTraceFree (fE 0)) =
              Ev (A (YF 0) (fE 0)) - (1 / 2 : ℂ) • (endWeight • p) := by
            change Ev (A (YF 0 - (1 / 2 : ℂ) • endSplit) (fE 0)) = _
            rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, hSplit]
          change (2 : ℂ) • Ev (A endFirstFTraceFree (fE 0)) +
            Ev (b z (endPositiveE 0) +
              b (-quaternionicCompactLineSymmetricLieAction r (TauCeti.slFinTwoBasis ℂ 2) z)
                (endPositiveE 0)) = 0 at hf
          rw [hTrace] at hf
          have hneg (y : Sym[ℂ]^r (ℂ × ℂ)) : Ev (b (-y) (endPositiveE 0)) =
              -φ (u ⊗ₜ[ℂ] y) := by
            rw [hEvalE, TensorProduct.tmul_neg, map_neg] <;> rfl
          simp only [map_add, map_neg, hEvalE, hEvalF] at he
          simp only [map_add, hneg, hEvalE] at hf
          change (2 : ℂ) • Ev (A (YE 0) (fF 0)) + (-(p + p) + q) = 0 at he
          change (2 : ℂ) • (Ev (A (YF 0) (fE 0)) - (1 / 2 : ℂ) • (endWeight • p)) +
            (p + -d) = 0 at hf
          exact quaternionicEnd_first_difference endWeight p q d _ _ he hf
        exact ⟨hResidual, hFirst⟩
      have hEndKernelContradiction (hEnd : wallU = wallV) : False := by
        let a := galleryChamber i.castSucc
        let T := (hActualEndDetectedConstituent hEnd).choose
        refine (hActualEndPairedFrobenius hEnd).elim fun r hdata0 ↦ ?_
        refine (hdata0).elim fun J hdata1 ↦ ?_
        have hpositive := hdata1.2.1
        have hnegative := hdata1.2.2.1
        have hnonzero := hdata1.2.2.2.1
        have hline := hdata1.2.2.2.2.1
        have hbound := hdata1.2.2.2.2.2
        let fline := (((endTensorFrobeniusMap a kernelMap).comp T.incl.toLinearMap).comp J).comp
          (TensorProduct.map endDefiningLine LinearMap.id)
        have hsmall := hEndSmallFrobeniusTypes hEnd r hbound fline hnonzero hline
        have hPositiveAction : ∀ (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
            (z : Sym[ℂ]^r (ℂ × ℂ)) (u : endPositiveDefining),
            (chamberFamily t.val a).action (quaternionicFirstEndInclusion s m hs
              (endCompactProductInclusion (X, 0))) (endDetectedPositiveMap r T J z u) =
                endDetectedPositiveMap r T J z (minusculeDefiningLieHom X u) := by
          refine endPositiveStandardEquiv.surjective.forall.mpr ?_
          intro Y z u
          let b := endPositiveToStandard u ⊗ₜ[ℂ] z
          have hJ' : (J (endPositiveToStandard
              (minusculeDefiningLieHom (endPositiveStandardEquiv Y) u) ⊗ₜ[ℂ] z)).val =
                detectingTensorAction (endTensorLocalHom a (endPositiveStandardEquiv Y, 0)) (J b).val := by
            exact (congrArg (fun y ↦ (J (y ⊗ₜ[ℂ] z)).val)
              (hEndPositiveToStandardAction Y u)).trans
                ((congrArg Subtype.val (hpositive Y b)).trans
                  (hEndLocalActionOriginal a T (endPositiveStandardEquiv Y, 0) (J b)))
          have he := quaternionicFirstEndCompactMap_intertwines n m (chamberFamily t.val a) kernelMap
            ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm
              (endPositiveStandardEquiv Y, 0)) (chamberUntwistedTensorVector a (J b).val)
          exact he.trans (congrArg (fun w ↦ kernelMap w)
            ((hEndChamberVectorPositiveAction a (endPositiveStandardEquiv Y) (J b).val).trans
              (congrArg (chamberUntwistedTensorVector a) hJ'.symm)))
        have hvanish (w : Fin 1 ⊕ Fin 1 → ℂ) (z : Sym[ℂ]^r (ℂ × ℂ)) :
            quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a
              (endPositiveContraction a w (endDetectedPositiveMap r T J z)
                (∑ j, endPositiveBasisTensor j)) = 0 :=
          (congrArg (fun U ↦ quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a
            (endPositiveContraction a w (endDetectedPositiveMap r T J z) U))
              hEndPositiveSymplecticTensor_sum.symm).trans
            (hEndKernelContractionEvaluationZero hEnd w (endDetectedPositiveMap r T J z)
              (fun X u ↦ (hPositiveAction X z u).symm)
              (fun u ↦ hNormalizedKernelPoint (chamberUntwistedTensorVector a
                (J (endPositiveToStandard u ⊗ₜ[ℂ] z)).val)))
        have hNegativeAction (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ)
            (z : Sym[ℂ]^r (ℂ × ℂ)) (u : endPositiveDefining) :
            (chamberFamily t.val a).action (quaternionicFirstEndInclusion s m hs
              (endCompactProductInclusion (0, Y))) (endDetectedPositiveMap r T J z u) =
                endDetectedPositiveMap r T J
                  (quaternionicCompactMatrixAction 1 (quaternionicCompactLineSymmetric r)
                    (exchangeSignLieEquiv (Fin 1) Y) z) u := by
          let Y' := exchangeSignLieEquiv (Fin 1) Y
          let b := endPositiveToStandard u ⊗ₜ[ℂ] z
          have hj := hnegative Y' b
          have hJ' := (congrArg Subtype.val hj).trans
            (hEndLocalActionOriginal a T (0, Y') (J b))
          have he := quaternionicFirstEndCompactMap_intertwines n m (chamberFamily t.val a) kernelMap
            ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm (0, Y))
              (chamberUntwistedTensorVector a (J b).val)
          exact he.trans (congrArg (fun w ↦ kernelMap w)
            ((hEndChamberVectorNegativeAction a Y (J b).val).trans
              (congrArg (chamberUntwistedTensorVector a) hJ'.symm)))
        let k := quaternionicChamberDegrees a lam 0
        let x : ℂ := quaternionicChamberExponents a (F.exponentsAt t.val) 0
        let endWeight : ℂ := 2 * x + 2 * (m : ℂ) + 3
        let φ := fline
        let u : ℂ × ℂ := (1, 0)
        let v : ℂ × ℂ := (0, 1)
        let Ev := (endCoefficientProjection a).comp
          (quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a)
        let A := (chamberFamily t.val a).action.comp (quaternionicFirstEndInclusion s m hs)
        let b := endDetectedPositiveMap r T J
        have hEval (c : ℂ × ℂ) (w : endPositiveDefining)
            (hw : endPositiveToStandard w = endDefiningLine c) (z : Sym[ℂ]^r (ℂ × ℂ)) :
            Ev (b z w) = φ (c ⊗ₜ[ℂ] z) :=
          (hEndTensorOriginalEvaluation a kernelMap
            (J (endPositiveToStandard w ⊗ₜ[ℂ] z)).val).symm.trans
              (congrArg (fun y ↦ endTensorFrobeniusMap a kernelMap (J (y ⊗ₜ[ℂ] z)).val) hw)
        have hEvalE := hEval u (endPositiveE 0) hEndPositiveFirstE
        have hEvalF := hEval v (endPositiveF 0) hEndPositiveFirstF
        refine (lineIntertwiner_nonzero_on_first_vector r k φ hnonzero hline).elim fun z hz ↦ ?_
        change φ (u ⊗ₜ[ℂ] z) ≠ 0 at hz
        let p := φ (u ⊗ₜ[ℂ] z)
        let q := φ (v ⊗ₜ[ℂ] quaternionicCompactLineSymmetricLieAction r
          (TauCeti.slFinTwoBasis ℂ 0) z)
        let d := φ (u ⊗ₜ[ℂ] quaternionicCompactLineSymmetricLieAction r
          (TauCeti.slFinTwoBasis ℂ 2) z)
        let YE (j : Fin (1 + m)) := endNoncompactSlice endNegativeE (endPositiveE j)
        let YF (j : Fin (1 + m)) := endNoncompactSlice endNegativeE (endPositiveF j)
        let fE (j : Fin (1 + m)) := b z (endPositiveE j)
        let fF (j : Fin (1 + m)) := b z (endPositiveF j)
        let term (j : Fin (1 + m)) := Ev (A (YE j) (fF j)) - Ev (A (YF j) (fE j))
        have hSpectral (r₀ : ℝ) (hr₀ : 0 < r₀) (Y)
            (hY : ⁅endSplit, ⁅endSplit, Y⁆⁆ = (r₀ : ℂ) ^ 2 • Y) (w : (chamberFamily t.val a).V) :
            (r₀ : ℂ) • Ev (A Y w) + Ev (A ⁅endSplit, Y⁆ w) = 0 := by
          have push {V W : Type} [AddCommMonoid V] [Module ℂ V]
              [AddCommMonoid W] [Module ℂ W] (e : V →ₗ[ℂ] W)
              {u v : V} (h : (r₀ : ℂ) • u + v = 0) :
              (r₀ : ℂ) • e u + e v = 0 := by
            rw [← map_smul, ← map_add, h, map_zero]
          exact push (endCoefficientProjection a)
            (hEndChamberSpectralEvaluation a r₀ hr₀ Y hY w)
        have hCompact (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
            (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) (w : endPositiveDefining) :
            A (endCompactProductInclusion (X, Y)) (b z w) =
              b z (minusculeDefiningLieHom X w) +
              b (quaternionicCompactMatrixAction 1 (quaternionicCompactLineSymmetric r)
                (exchangeSignLieEquiv (Fin 1) Y) z) w := by
          have h : (X, Y) = (X, 0) + (0, Y) :=
            Prod.ext (add_zero _).symm (zero_add _).symm
          let D := A.comp endCompactProductInclusion
          exact (LinearMap.congr_fun ((congrArg D h).trans (map_add D _ _)) (b z w)).trans
            (congrArg₂ (· + ·) (hPositiveAction X z w) (hNegativeAction Y z w))
        have hbzero (w : endPositiveDefining) : b 0 w = 0 := by
          let e := (kernelMap.toLinearMap.comp (chamberUntwistedTensorVector a)).comp
            (T.incl.toLinearMap.comp J)
          exact map_zero (e.comp ((TensorProduct.mk ℂ _ _) (endPositiveToStandard w)))
        have hSplit : Ev (A endSplit (fE 0)) = endWeight • p := by
          have hv := quaternionicResidualOrdinarySplitParabolicElement_val 1 m ![1]
          exact (congrArg (fun Y ↦ Ev (A Y (fE 0))) hv.symm).trans
            ((congrArg (endCoefficientProjection a) (hEndChamberSplitEvaluation a (fE 0))).trans
              (((endCoefficientProjection a).map_smul endWeight
                  (quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a (fE 0))).trans
                (congrArg (fun y ↦ endWeight • y) (hEvalE z))))
        have hdiff := hEndDifferences r z A Ev b φ endWeight hEvalE hEvalF
          hSpectral hCompact hbzero hSplit
        have hSum : (∑ j, term j) = 0 := by
          let C := Ev.comp (endPositiveContraction a endNegativeE (b z))
          have hTerm (j : Fin (1 + m)) : C (endPositiveBasisTensor j) = term j :=
            map_sub C (endPositiveE j ⊗ₜ[ℂ] endPositiveF j)
              (endPositiveF j ⊗ₜ[ℂ] endPositiveE j)
          exact (Finset.sum_congr rfl (fun j _ ↦ (hTerm j).symm)).trans
            ((map_sum C endPositiveBasisTensor Finset.univ).symm.trans
              ((congrArg (endCoefficientProjection a) (hvanish endNegativeE z)).trans
                (map_zero (endCoefficientProjection a))))
        have hCorrection := quaternionicEndPairedLineCorrection _ r fline
          (hsmall.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.2)) hline z
        change -((1 / 2 : ℂ) • q) - (1 / 2 : ℂ) • d =
          (if k = 0 then (3 / 2 : ℂ) else 0) • p at hCorrection
        let κ : ℝ := if k = 0 then (m : ℝ) + 3 / 2 else (m : ℝ)
        have hscalar : ((κ : ℂ) - x) • p = 0 :=
          quaternionicEnd_scalar_smul_eq_zero k x p q d term hdiff.1 hdiff.2 hSum hCorrection
        have hnonzero : (κ : ℂ) - x ≠ 0 := by
          intro hzero
          have hratio := hEndActualScalar hEnd
          change ((κ : ℂ) - x) / ((κ : ℂ) + x) ≠ 0 at hratio
          exact hratio (by rw [hzero, zero_div])
        exact hz ((smul_eq_zero.mp hscalar).resolve_left hnonzero)
      have hDetectedExchangeTypes (a : QuaternionicOrdinaryChamber s)
          (f : TauCeti.Comodule.Hom ℂ globalCoordinates
            (Fin τ.dim → ℂ) (chamberFamily t.val a).V) (hf : f ≠ 0)
          (e : Fin 2 ↪ Fin s) (he : lam (e 0) ≤ 1)
          (hminus : lam (e 0) = 1 → minusculeShiftDegree σ = -1) :
          ∃ (T : LieSubmodule ℂ (exchangePlaneLocalLie (e.trans (Fin.castAddEmb m)) e)
              ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)))
            (θ : Weight 2),
            T ≤ exchangePlaneComplementWeightSpace
              (V := Fin detectingPositive.dim → ℂ) (W := Fin detectingNegative.dim → ℂ)
              (e.trans (Fin.castAddEmb m)) e (∑ j : ExchangePlaneComplement e, lam j.val) ∧
            LieModule.IsIrreducible ℂ
              (exchangePlaneLocalLie (e.trans (Fin.castAddEmb m)) e) T ∧ θ 1 ≤ θ 0 ∧
            ExchangePlaneSubmoduleHighestRow (e.trans (Fin.castAddEmb m)) e T θ ∧
            ((exchangeCoefficientPairProjection lam e).comp (chamberTensorFrobeniusMap a f)).comp
              T.incl.toLinearMap ≠ 0 ∧
            ((lam (e 0) = 0 ∧ ((θ 0 = lam (e 1) ∧ θ 1 = 0) ∨
                (θ 0 = lam (e 1) + 1 ∧ θ 1 = 1))) ∨
              (lam (e 0) = 1 ∧ ((θ 0 = lam (e 1) ∧ θ 1 = 1) ∨
                (θ 0 = lam (e 1) + 1 ∧ θ 1 = 0)))) ∧
            (lam (e 0) = 0 → minusculeShiftDegree σ = -1 → θ 0 = lam (e 1) ∧ θ 1 = 0) := by
        obtain ⟨w, hw, hFw, hComplement⟩ := hChamberTensorHighest a f hf
        apply originalQuaternionicTensor_exists_detected_small_local_type
          positivePredecessor n detectingPositive detectingNegative
          detectingPositiveRow detectingNegativeRow lam σ
          hDetectingPositiveDegree hDetectingNegativeCast positiveHighest negativeHighest
          hpHighest hnHighest (e.trans (Fin.castAddEmb m)) e (lam (e 0)) (lam (e 1))
          he rfl rfl hminus (chamberTensorFrobeniusMap a f) ?_ w ?_ hFw
        · intro j X v
          exact hChamberTensorLine a f (e j) X v
        · exact hComplement e
      have hMovingExchangeDetection (e : Fin 2 ↪ Fin s) (he : e 0 ∈ F.moving) :=
        hDetectedExchangeTypes (galleryChamber i.castSucc) kernelMap hKernelNonzero e
          (F.moving_degree (e 0) he) (hMovingOneNegative he)
      have hMovingWallDetection (e : Fin 2 ↪ Fin s) (he : e 0 ∈ F.moving)
          (hsupport : (e 0 = wallU ∧ e 1 = wallV) ∨ (e 0 = wallV ∧ e 1 = wallU)) :
          ∃ (T : LieSubmodule ℂ (exchangePlaneLocalLie (e.trans (Fin.castAddEmb m)) e)
              ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)))
            (θ : Weight 2),
            T ≤ exchangePlaneComplementWeightSpace
              (V := Fin detectingPositive.dim → ℂ) (W := Fin detectingNegative.dim → ℂ)
              (e.trans (Fin.castAddEmb m)) e (∑ j : ExchangePlaneComplement e, lam j.val) ∧
            LieModule.IsIrreducible ℂ
              (exchangePlaneLocalLie (e.trans (Fin.castAddEmb m)) e) T ∧ θ 1 ≤ θ 0 ∧
            ExchangePlaneSubmoduleHighestRow (e.trans (Fin.castAddEmb m)) e T θ ∧
            ((exchangeCoefficientPairProjection lam e).comp
              (chamberTensorFrobeniusMap (galleryChamber i.castSucc) kernelMap)).comp
                T.incl.toLinearMap ≠ 0 ∧
            ((lam (e 0) = 0 ∧ ((θ 0 = lam (e 1) ∧ θ 1 = 0) ∨
                (θ 0 = lam (e 1) + 1 ∧ θ 1 = 1))) ∨
              (lam (e 0) = 1 ∧ ((θ 0 = lam (e 1) ∧ θ 1 = 1) ∨
                (θ 0 = lam (e 1) + 1 ∧ θ 1 = 0)))) ∧
            θ 1 ≤ 1 ∧
            ((θ 0 = max (lam (e 0)) (lam (e 1)) ∧ θ 1 = min (lam (e 0)) (lam (e 1))) ∨
              (((exchangeThreshold (lam (e 0)) (lam (e 1)) θ : ℝ) : ℂ) - wallParameter) /
                (exchangeThreshold (lam (e 0)) (lam (e 1)) θ + wallParameter) ≠ 0) := by
        obtain ⟨T, θ, hTK, hIrred, hDom, hHighest, hCoefficient, hRows, hMinus⟩ :=
          hMovingExchangeDetection e he
        have hSmall : θ 1 ≤ 1 := by
          rcases hRows with ⟨_, h⟩ | ⟨_, h⟩ <;> rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
        exact ⟨T, θ, hTK, hIrred, hDom, hHighest, hCoefficient, hRows, hSmall,
          hWallDetectedScalar (e 0) (e 1) he hsupport θ hDom hRows hMinus⟩
      have hDetectedAtExchange (hExchange : wallU ≠ wallV) :=
        hMovingWallDetection (exchangeSmallPair hExchange) (hExchangeSmallMoving hExchange)
          (hExchangeSmallSupport hExchange)
      have hExchangeActualTransitionScalar (hExchange : wallU ≠ wallV) (θ : Weight 2)
          (hθ : (((exchangeThreshold (lam (exchangeSmallPair hExchange 0))
            (lam (exchangeSmallPair hExchange 1)) θ : ℝ) : ℂ) - wallParameter) /
            (exchangeThreshold (lam (exchangeSmallPair hExchange 0))
              (lam (exchangeSmallPair hExchange 1)) θ + wallParameter) ≠ 0) :
          let a := galleryChamber i.castSucc
          let e := exchangeOrderedPair hExchange
          let x := quaternionicChamberExponents a (F.exponentsAt t.val)
          let «μ» := quaternionicChamberDegrees a lam
          (x (e 0) : ℂ) - (x (e 1) : ℂ) +
            (((exchangeCasimir (max («μ» (e 0)) («μ» (e 1)) : ℕ) (min («μ» (e 0)) («μ» (e 1)) : ℕ) : ℝ) : ℂ) -
              (exchangeCasimir (θ 0 : ℝ) (θ 1 : ℝ) : ℝ)) / 2 ≠ 0 := by
        intro a e x «μ»
        let f := exchangeSmallPair hExchange
        let original := e.trans a.1.symm.toEmbedding
        have hperm : f = original ∨ f =
            (Equiv.swap (0 : Fin 2) 1).toEmbedding.trans original :=
          (hMovingOriginalPair (exchangeOrderedPair hExchange)
            (hExchangeChamberIdentity hExchange).choose_spec.2.2.1).choose_spec.1
        have hμ (j : Fin 2) : «μ» (e j) = lam (original j) := rfl
        have hmax : max («μ» (e 0)) («μ» (e 1)) = max (lam (f 0)) (lam (f 1)) := by
          rw [hμ, hμ]
          rcases hperm with h | h
          · rw [h]
          · simpa only [h, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
              Equiv.swap_apply_left, Equiv.swap_apply_right] using
                max_comm (lam (original 0)) (lam (original 1))
        have hmin : min («μ» (e 0)) («μ» (e 1)) = min (lam (f 0)) (lam (f 1)) := by
          rw [hμ, hμ]
          rcases hperm with h | h
          · rw [h]
          · simpa only [h, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
              Equiv.swap_apply_left, Equiv.swap_apply_right] using
                min_comm (lam (original 0)) (lam (original 1))
        have hx : x (e 0) - x (e 1) = wallParameter :=
          (hExchangeChamberIdentity hExchange).choose_spec.2.2.2
        change ((exchangeThreshold (lam (f 0)) (lam (f 1)) θ : ℂ) - wallParameter) /
          ((exchangeThreshold (lam (f 0)) (lam (f 1)) θ : ℂ) + wallParameter) ≠ 0 at hθ
        intro h
        apply hθ
        have hnum : (exchangeThreshold (lam (f 0)) (lam (f 1)) θ : ℂ) - wallParameter = 0 := by
          dsimp only [exchangeThreshold]
          rw [← hmax, ← hmin]
          exact hThresholdDifference (x (e 0)) (x (e 1)) _ _ wallParameter hx h
        rw [hnum, zero_div]
      by_cases hEnd : wallU = wallV
      · exact hEndKernelContradiction hEnd
      · let a := galleryChamber i.castSucc
        let e := exchangeOrderedPair hEnd
        let f := exchangeSmallPair hEnd
        let b := e.trans a.1.symm.toEmbedding
        obtain ⟨T, θ, hTK, hIrred, hDom, hHighest, hCoefficient, hRows, hSmall, hRegular⟩ :=
          hDetectedAtExchange hEnd
        letI : SMul ℂ T := ⟨fun c v ↦ ⟨c • v.val, T.smul_mem c v.property⟩⟩
        obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin 2),
            ((π.toEmbedding.trans e).trans a.1.symm.toEmbedding) = f := by
          have hperm : f = b ∨ f = (Equiv.swap (0 : Fin 2) 1).toEmbedding.trans b :=
            (hMovingOriginalPair (exchangeOrderedPair hEnd)
              (hExchangeChamberIdentity hEnd).choose_spec.2.2.1).choose_spec.1
          rcases hperm with h | h
          · refine ⟨Equiv.refl (Fin 2), ?_⟩
            rw [h]
            ext j
            rfl
          · refine ⟨Equiv.swap (0 : Fin 2) 1, ?_⟩
            rw [h]
            ext j
            rfl
        let l := exchangePlaneLocalLie (f.trans (Fin.castAddEmb m)) f
        let R := (LieModule.toEnd ℂ l T).comp
          (exchangePlaneLocalLieEquiv (f.trans (Fin.castAddEmb m)) f).toLieHom
        let Rordered := R.comp (symplecticCoordinateLieEquiv π).symm.toLieHom
        let j : T →ₗ[ℂ] (chamberFamily t.val a).V :=
          kernelMap.toLinearMap.comp ((chamberUntwistedTensorVector a).comp T.incl.toLinearMap)
        have hJ (X : exchangeLie) (u : T) :
            (chamberFamily t.val a).action (exchangeAmbientLieHom s m e X.val) (j u) = j (Rordered X u) := by
          have h := hExchangeChamberTensorAction a e π kernelMap
            ((symplecticCoordinateLieEquiv π).symm X) u.val
          have hX := congrArg (fun Z : exchangeLie ↦ (chamberFamily t.val a).action
            (exchangeAmbientLieHom s m e Z.val) (j u)) ((symplecticCoordinateLieEquiv π).apply_symm_apply X)
          have hb := congrArg (fun b : Fin 2 ↪ Fin s ↦ detectingTensorAction
            (exchangePlanePairedLieHom (b.trans (Fin.castAddEmb m)) b
              ((symplecticCoordinateLieEquiv π).symm X)) u.val) hπ
          have hval : (Rordered X u).val =
              detectingTensorAction (exchangePlanePairedLieHom (f.trans (Fin.castAddEmb m)) f
                ((symplecticCoordinateLieEquiv π).symm X)) u.val := by
            change exchangeTensorCompactLieAction (p := positivePredecessor) (q := n)
              (V := Fin detectingPositive.dim → ℂ) (W := Fin detectingNegative.dim → ℂ)
                (exchangePlanePairedLieHom (f.trans (Fin.castAddEmb m)) f
                  ((symplecticCoordinateLieEquiv π).symm X)) u.val = _
            exact congrArg (fun A ↦ A (exchangePlanePairedLieHom (f.trans (Fin.castAddEmb m)) f
              ((symplecticCoordinateLieEquiv π).symm X)) u.val) hDetectingTensorLieLinear
          exact hX.symm.trans (h.trans (congrArg (fun w ↦ kernelMap (chamberUntwistedTensorVector a w))
            (hb.trans hval.symm)))
        have hJProjection :
            ((exchangeCoefficientPairProjection lam f).comp
              (quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a)).comp j ≠ 0 := by
          intro hzero
          apply hCoefficient
          refine LinearMap.ext fun u ↦ ?_
          have h := LinearMap.congr_fun hzero u
          change exchangeCoefficientPairProjection lam f
            (quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a
              (kernelMap (chamberUntwistedTensorVector a u.val))) = 0 at h
          exact (congrArg (exchangeCoefficientPairProjection lam f)
            (hChamberTensorOriginalEvaluation a kernelMap u.val)).trans h
        letI exchangeFibreGroup («η» : Weight 2) :
            AddCommGroup (⨂[ℂ] k : Fin 2, Sym[ℂ]^(«η» k) (ℂ × ℂ)) :=
          Module.addCommMonoidToAddCommGroup ℂ
        have hProjectedFrobeniusSection :
            let G := ⨁ _ : Fin 2, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
            let μ₀ : Weight 2 := fun j ↦ lam (f j)
            let W₂ := ⨂[ℂ] j : Fin 2, Sym[ℂ]^(μ₀ j) (ℂ × ℂ)
            letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T R
            letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T R
            letI : LieRingModule G T := LieRingModule.compLieHom T (exchangeIndependentModuleAction T)
            letI : LieModule ℂ G T := LieModule.compLieHom T (exchangeIndependentModuleAction T)
            letI : LieRingModule G W₂ := LieRingModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction μ₀)
            letI : LieModule ℂ G W₂ := LieModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction μ₀)
            ∃ (Φ : T →ₗ⁅ℂ,G⁆ W₂) (ψ : W₂ →ₗ⁅ℂ,G⁆ T), Φ ≠ 0 ∧
              (∀ u, Φ u = exchangeCoefficientPairProjection lam f
                (quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a (j u))) ∧
              ∀ w, Φ (ψ w) = w := by
          intro G μ₀ W₂
          letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T R
          letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T R
          letI : LieRingModule G T := LieRingModule.compLieHom T (exchangeIndependentModuleAction T)
          letI : LieModule ℂ G T := LieModule.compLieHom T (exchangeIndependentModuleAction T)
          letI : LieRingModule G W₂ := LieRingModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction μ₀)
          letI : LieModule ℂ G W₂ := LieModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction μ₀)
          refine (exchangePlane_exists_independent_frobenius_restriction
            (p := positivePredecessor) (q := n)
            (V := Fin detectingPositive.dim → ℂ) (W := Fin detectingNegative.dim → ℂ)
            (f.trans (Fin.castAddEmb m)) f lam (chamberTensorFrobeniusMap a kernelMap)
            (fun k X w ↦ hChamberTensorLine a kernelMap (f k) X w) T).elim ?_
          intro Φ hΦ
          have hΦ₀ : Φ ≠ 0 := by
            intro hz
            apply hCoefficient
            exact hΦ.symm.trans (congrArg LieModuleHom.toLinearMap hz)
          refine (exchangeIndependent_frobenius_section μ₀ (M := T) Φ hΦ₀).elim ?_
          intro ψ hψ
          refine ⟨Φ, ψ, hΦ₀, fun u ↦ ?_, hψ.1⟩
          have h := LinearMap.congr_fun hΦ u
          change Φ u = exchangeCoefficientPairProjection lam f
            (chamberTensorFrobeniusMap a kernelMap u.val) at h
          exact h.trans (congrArg (exchangeCoefficientPairProjection lam f)
            (hChamberTensorOriginalEvaluation a kernelMap u.val))
        have hJTop (u : T) :
            let z := quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a (j u)
            exchangeFibreCartan f z = ((∑ k : ExchangePlaneComplement f, lam k.val : ℕ) : ℂ) • z := by
          intro z
          let b := ∑ k : ExchangePlaneComplement f, lam k.val
          have ht := (mem_exchangePlaneComplementWeightSpace
            (p := positivePredecessor) (q := n)
            (V := Fin detectingPositive.dim → ℂ) (W := Fin detectingNegative.dim → ℂ)
            (f.trans (Fin.castAddEmb m)) f b u.val).mp (hTK u.property)
          have hz : chamberTensorFrobeniusMap a kernelMap u.val = z :=
            hChamberTensorOriginalEvaluation a kernelMap u.val
          exact (congrArg (exchangeFibreCartan f) hz.symm).trans
            ((hExchangeFrobeniusCartan a kernelMap f u.val).symm.trans
              ((congrArg (chamberTensorFrobeniusMap a kernelMap) ht).trans
                ((map_smul (chamberTensorFrobeniusMap a kernelMap) (b : ℂ) u.val).trans
                  (congrArg (fun v ↦ (b : ℂ) • v) hz))))
        have hJKernel (u : T) :
            GKModule.linearMap (normalizingScalar⁻¹ • KS.operator t.val
              (galleryChamber i.castSucc) (galleryChamber i.succ) (hGalleryStepRegular i)) (j u) = 0 :=
          hNormalizedKernelPoint (chamberUntwistedTensorVector a u.val)
        let cT : ℂ := exchangeCasimir (θ 0 : ℝ) (θ 1 : ℝ)
        have hHighestVector : ∃ v : T, v ≠ 0 ∧
            (∀ x y : ℂ, R (exchangeH x y) v = ((θ 0 : ℂ) * x + (θ 1 : ℂ) * y) • v) ∧
            R (exchangeE 0) v = 0 ∧ R (exchangeE 1) v = 0 := hHighest
        have hCasimir (u : T) : exchangeCasimirOfAction (T := T) R u = cT • u := by
          letI : LieModule.IsIrreducible ℂ l T := hIrred
          letI : Nontrivial T := LieModule.nontrivial_of_isIrreducible ℂ l T
          letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T R
          letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T R
          letI : LieModule.IsIrreducible ℂ exchangeLie T :=
            lieIrreducible_pullback_equiv (exchangePlaneLocalLieEquiv (f.trans (Fin.castAddEmb m)) f)
          obtain ⟨v, hv, hc, hE₀, hE₁⟩ := hHighestVector
          exact exchangeCompactCasimir_small_highest θ hDom hSmall v hv hc hE₀ hE₁ u
        have hActualCasimir (u : T) :
            letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T Rordered
            letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T Rordered
            exchangeCompactCasimir u = cT • u := by
          exact (LinearMap.congr_fun (exchangeCasimir_reorder R π) u).trans (hCasimir u)
        letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T Rordered
        letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T Rordered
        let p₂ := exchangeNoncompact (Fin 2)
        let x := quaternionicChamberExponents a (F.exponentsAt t.val)
        let «μ» := quaternionicChamberDegrees a lam
        let S := chamberFamily t.val a
        let Ev := quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a
        let L : (p₂ ⊗[ℂ] T) →ₗ[ℂ] S.V :=
          (TensorProduct.lift (S.action.comp (exchangeAmbientLieHom s m e)).toLinearMap).comp
            (TensorProduct.map p₂.incl.toLinearMap j)
        let A := normalizingScalar⁻¹ • KS.operator t.val a (galleryChamber i.succ)
          (hGalleryStepRegular i)
        have hLKernel (w : p₂ ⊗[ℂ] T) : GKModule.linearMap A (L w) = 0 := by
          induction w using TensorProduct.induction_on with
          | zero => simp only [map_zero]
          | add y z hy hz => simp only [map_add, hy, hz, add_zero]
          | tmul Y u =>
            change GKModule.linearMap A (S.action (exchangeAmbientLieHom s m e Y.val) (j u)) = 0
            exact hNormalizedKernelStable (exchangeAmbientLieHom s m e Y.val) (j u) (hJKernel u)
        have hLCompact (X : exchangeLie) (w : p₂ ⊗[ℂ] T) :
            S.action (exchangeAmbientLieHom s m e X.val) (L w) = L ⁅X, w⁆ := by
          let B := S.action.comp (exchangeAmbientLieHom s m e)
          induction w using TensorProduct.induction_on with
          | zero => simp only [map_zero, lie_zero]
          | add y z hy hz => simp only [map_add, lie_add, hy, hz]
          | tmul Y u =>
            have hTensor : ⁅X, Y ⊗ₜ[ℂ] u⁆ =
                ⁅X, Y⁆ ⊗ₜ[ℂ] u + Y ⊗ₜ[ℂ] ⁅X, u⁆ :=
              TensorProduct.LieModule.lie_tmul_right X Y u
            have hComm := congrArg (fun B' : Module.End ℂ S.V ↦ B' (j u))
              (B.map_lie X.val Y.val)
            change B ⁅X.val, Y.val⁆ (j u) =
              B X.val (B Y.val (j u)) - B Y.val (B X.val (j u)) at hComm
            have hL := (congrArg L hTensor).trans (L.map_add _ _)
            refine Eq.trans ?_ hL.symm
            exact (sub_add_cancel (B X.val (B Y.val (j u))) (B Y.val (B X.val (j u)))).symm.trans
              (congrArg₂ (fun v w : S.V ↦ v + w) hComm.symm (congrArg (B Y.val) (hJ X u)))
        have hAdjacent : (e 0).val = (e 1).val + 1 :=
          (hExchangeChamberIdentity hEnd).choose_spec.1
        have hTraceTransport {V W Z : Type}
            [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
            [LieRingModule exchangeLie V] [LieModule ℂ exchangeLie V]
            [AddCommGroup Z] [Module ℂ Z] (F₀ : V →ₗ[ℂ] W) (E : W →ₗ[ℂ] Z)
            (c : ℂ) (w : p₂ ⊗[ℂ] V) (y : W)
            (hy : y = c • exchangeTraceCoefficient F₀ w) :
            E y = c • exchangeTraceCoefficient (E.comp F₀) w := by
          have hTrace : E.comp (exchangeTraceCoefficient F₀) =
              exchangeTraceCoefficient (E.comp F₀) := by
            apply TensorProduct.ext'
            intro Y v
            exact (congrArg E (exchangeTraceCoefficient_tmul F₀ Y v)).trans
              ((E.map_smul (exchangeFirstPlaneTrace Y.val) (F₀ v)).trans
                (exchangeTraceCoefficient_tmul (E.comp F₀) Y v).symm)
          exact (congrArg E hy).trans ((E.map_smul c _).trans
            (congrArg (fun z ↦ c • z) (LinearMap.congr_fun hTrace w)))
        have hReverseFormula {U : Type} [AddCommGroup U] [Module ℂ U]
            [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
            (cU : ℂ) («ι» : U →ₗ⁅ℂ,exchangeLie⁆ (p₂ ⊗[ℂ] T))
            (hU : ∀ u : U, exchangeCompactCasimir u = cU • u) (u : U) :
            Ev (L («ι» u)) =
              ((x (e 0) : ℂ) - (x (e 1) : ℂ) + (cU - cT) / 2) •
                exchangeTraceCoefficient (Ev.comp j) («ι» u) := by
          let Z := quaternionicResidualOrdinarySymmetricCoefficient s m «μ»
          let N := quaternionicResidualOrdinaryNormalizedData s m (quaternionicResidualRegularParameters s)
          let P := originalQuaternionicSymplecticCartanPair (s + m) s
          let ev₀ := N.parameterEvaluation P.preservesBracket
            (quaternionicResidualOrdinaryStandardParameters s m «μ» x) Z
          let E := quaternionicChamberFibreCoordinates s m lam a
          exact hTraceTransport (ev₀.comp j) E.toLinearMap
            ((x (e 0) : ℂ) - (x (e 1) : ℂ) + (cU - cT) / 2) («ι» u) (ev₀ (L («ι» u)))
            (exchangeAmbientEvaluatedAction_transition s m e (U := T) hAdjacent «μ» x cT cU j
              hJ hActualCasimir «ι» hU u)
        let cBottom : ℂ :=
          exchangeCasimir (max («μ» (e 0)) («μ» (e 1)) : ℕ) (min («μ» (e 0)) («μ» (e 1)) : ℕ)
        have hAdditionalTestNonzero {U : Type} [AddCommGroup U] [Module ℂ U]
            [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
            («ι» : U →ₗ⁅ℂ,exchangeLie⁆ (p₂ ⊗[ℂ] T))
            (hU : ∀ u : U, exchangeCompactCasimir u = cBottom • u)
            (hExtra : (((exchangeThreshold (lam (f 0)) (lam (f 1)) θ : ℝ) : ℂ) - wallParameter) /
                (exchangeThreshold (lam (f 0)) (lam (f 1)) θ + wallParameter) ≠ 0)
            (u : U) (hTrace : exchangeTraceCoefficient (Ev.comp j) («ι» u) ≠ 0) :
            Ev (L («ι» u)) ≠ 0 := by
          rw [hReverseFormula cBottom «ι» hU u]
          exact smul_ne_zero (hExchangeActualTransitionScalar hEnd θ hExtra) hTrace
        have hExchangeTarget :
            galleryChamber i.succ = quaternionicExchangeChamber s e a :=
          (hExchangeChamberIdentity hEnd).choose_spec.2.1
        let LowestLift {U : Type} [AddCommGroup U] [Module ℂ U]
            [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
            (g : U →ₗ[ℂ] S.V) : Prop :=
          ∃ j₀ : U →ₗ[ℂ] (Fin δ.dim → ℂ),
            (∀ (X : exchangeLie) (u : U), lowestMap (j₀ ⁅X, u⁆) =
              S.action (exchangeAmbientLieHom s m e X.val) (lowestMap (j₀ u))) ∧
            (∀ u, Ev (g u) = Ev (lowestMap (j₀ u)))
        have hLiftKernel {U : Type} [AddCommGroup U] [Module ℂ U]
            [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
            (g : U →ₗ[ℂ] S.V) (hg : ∀ (X : exchangeLie) (u : U),
              S.action (exchangeAmbientLieHom s m e X.val) (g u) = g ⁅X, u⁆)
            (hLowest : LowestLift g) (hKer : ∀ u, GKModule.linearMap A (g u) = 0) :
            ∀ u, Ev (g u) = 0 := by
          refine Exists.elim hLowest fun j₀ h₀ ↦ ?_
          exact hExchangeKernelEvaluationOnLowest e hAdjacent hExchangeTarget
            (LieModule.toEnd ℂ exchangeLie U) g j₀ (fun X u ↦ (hg X u).symm)
            h₀.1 h₀.2 hKer
        let project := exchangeCoefficientPairProjection lam f
        let IsTop (z : ⨂[ℂ] j : Fin s, Sym[ℂ]^(lam j) (ℂ × ℂ)) :=
          exchangeFibreCartan f z = ((∑ k : ExchangePlaneComplement f, lam k.val : ℕ) : ℂ) • z
        let ProjectedLowestLift {U : Type} [AddCommGroup U] [Module ℂ U]
            [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
            (g : U →ₗ[ℂ] S.V) : Prop :=
          ∃ j₀ : U →ₗ[ℂ] (Fin δ.dim → ℂ),
            (∀ (X : exchangeLie) (u : U), lowestMap (j₀ ⁅X, u⁆) =
              S.action (exchangeAmbientLieHom s m e X.val) (lowestMap (j₀ u))) ∧
            (∀ u, IsTop (Ev (lowestMap (j₀ u)))) ∧
            (∀ u, project (Ev (g u)) = project (Ev (lowestMap (j₀ u))))
        have hLowestLiftOfProjection {U : Type} [AddCommGroup U] [Module ℂ U]
            [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
            (g : U →ₗ[ℂ] S.V) (htop : ∀ u, IsTop (Ev (g u)))
            (hLift : ProjectedLowestLift g) : LowestLift g := by
          refine Exists.elim hLift fun j₀ h₀ ↦ ?_
          exact ⟨j₀, h₀.1, fun u ↦ hExchangeFibreProjectionInjective f (htop u)
            (h₀.2.1 u) (h₀.2.2 u)⟩
        have hReverseTop {U : Type} [AddCommGroup U] [Module ℂ U]
            [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
            («ι» : U →ₗ⁅ℂ,exchangeLie⁆ (p₂ ⊗[ℂ] T))
            (hU : ∀ u : U, exchangeCompactCasimir u = cBottom • u) (u : U) :
            IsTop (Ev (L («ι» u))) := by
          exact exchangeTraceCoefficient_eigen (Ev.comp j) (exchangeFibreCartan f)
            ((∑ k : ExchangePlaneComplement f, lam k.val : ℕ) : ℂ)
            hJTop («ι» u) (hReverseFormula cBottom «ι» hU u)
        let G := ⨁ _ : Fin 2, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
        let ν : Weight 2 := fun k ↦ lam (f k)
        let W₂ := ⨂[ℂ] k : Fin 2, Sym[ℂ]^(ν k) (ℂ × ℂ)
        letI : LieRingModule G W₂ := LieRingModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction ν)
        letI : LieModule ℂ G W₂ := LieModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction ν)
        let V₀ := Fin lowestNegativeType.dim → ℂ
        let d₀ := quaternionicCompactMatrixLieHom s lowestNegativeType.action
        let inc₀ := (exchangePlaneLeviLieHom f).comp
          (LieHom.inl ℂ exchangeLie (LieAlgebra.Symplectic.sp (ExchangePlaneComplement f) ℂ))
        let d := d₀.comp inc₀
        letI : LieRingModule exchangeLie V₀ := LieRingModule.compLieHom V₀ d
        letI : LieModule ℂ exchangeLie V₀ := LieModule.compLieHom V₀ d
        let F₀ := lowestUntwistedFrobenius a lowestMap
        have hComplementDiagonal : exchangePlaneComplementTotal f =
            ∑ k : ExchangePlaneComplement f, (minusculeDiagonal (Pi.single k.val (1 : ℂ))).val := by
          have h := congrArg
            (LinearMap.snd ℂ (LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ)
              (LieAlgebra.Symplectic.sp (Fin s) ℂ)) (hExchangeComplementCartanSum f)
          simpa only [map_add, map_sum, LinearMap.snd_apply, Finset.sum_const_zero, add_zero] using h
        have hActualLowestComparison
            {U : Type} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
            [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
            [LieModule.IsIrreducible ℂ exchangeLie U]
            (v : U) (hv : v ≠ 0)
            (hH : ∀ x y : ℂ, ⁅exchangeH x y, v⁆ =
              ((max (ν 0) (ν 1) : ℕ) * (x : ℂ) + (min (ν 0) (ν 1) : ℕ) * (y : ℂ)) • v)
            (hE₀ : ⁅exchangeE 0, v⁆ = 0) (hE₁ : ⁅exchangeE 1, v⁆ = 0) :
            letI : LieRingModule G U := LieRingModule.compLieHom U (exchangeIndependentModuleAction U)
            letI : LieModule ℂ G U := LieModule.compLieHom U (exchangeIndependentModuleAction U)
            ∀ Φ : U →ₗ⁅ℂ,G⁆ W₂, Φ ≠ 0 →
              ∃ K : U →ₗ⁅ℂ,exchangeLie⁆ V₀,
                (∀ u, IsTop (F₀ (K u))) ∧ (∀ u, Φ u = project (F₀ (K u))) := by
          exact exchangeLowestCoefficient_lift n lam f lowestNegativeType F₀
            (hLowestUntwistedFrobeniusLineDifferential a lowestMap)
            hComplementDiagonal (hExchangeLowestFrame f) v hv hH hE₀ hE₁
        -- The same comparison transports both the bottom row and the
        -- return from an additional row to the prescribed chamber.
        have hOrderedLowestLift
            {U : Type} [AddCommGroup U] [Module ℂ U]
            [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
            (K : U →ₗ⁅ℂ,exchangeLie⁆ V₀) (g : U →ₗ[ℂ] S.V)
            (hKTop : ∀ u, IsTop (F₀ (K u)))
            (hKProj : ∀ u, project (Ev (g u)) = project (F₀ (K u))) :
            let D := (LieModule.toEnd ℂ exchangeLie U).comp (symplecticCoordinateLieEquiv π).symm.toLieHom
            letI : LieRingModule exchangeLie U := LieRingModule.compLieHom U D
            letI : LieModule ℂ exchangeLie U := LieModule.compLieHom U D
            ProjectedLowestLift g := by
          let K₀ := K.toLinearMap
          have hKLie (X : exchangeLie) (u : U) := K.map_lie X u
          intro D
          letI : LieRingModule exchangeLie U := LieRingModule.compLieHom U D
          letI : LieModule ℂ exchangeLie U := LieModule.compLieHom U D
          refine ⟨(chamberLowestVector a).comp K₀, ?_, hKTop, hKProj⟩
          intro X u
          change lowestMap (chamberLowestVector a (K₀ (D X u))) =
            S.action (exchangeAmbientLieHom s m e X.val) (lowestMap (chamberLowestVector a (K₀ u)))
          have h := hExchangeChamberLowestAction a e π lowestMap
            ((symplecticCoordinateLieEquiv π).symm X) (K₀ u)
          have hX := congrArg (fun Z : exchangeLie ↦ S.action (exchangeAmbientLieHom s m e Z.val)
            (lowestMap (chamberLowestVector a (K₀ u)))) ((symplecticCoordinateLieEquiv π).apply_symm_apply X)
          have hb := congrArg (fun b : Fin 2 ↪ Fin s ↦
            quaternionicCompactMatrixAction s lowestNegativeType.action (exchangePlaneLeviLieHom b
              ((symplecticCoordinateLieEquiv π).symm X, 0)) (K₀ u)) hπ
          exact (congrArg (fun z ↦ lowestMap (chamberLowestVector a z))
            ((hKLie ((symplecticCoordinateLieEquiv π).symm X) u).trans hb.symm)).trans
              (h.symm.trans hX)
        have hBottomComparison
            (hθ : θ 0 = max (lam (f 0)) (lam (f 1)) ∧ θ 1 = min (lam (f 0)) (lam (f 1))) :
            ProjectedLowestLift j := by
          letI : LieModule.IsIrreducible ℂ l T := hIrred
          letI : Nontrivial T := LieModule.nontrivial_of_isIrreducible ℂ l T
          letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T R
          letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T R
          letI : LieModule.IsIrreducible ℂ exchangeLie T :=
            lieIrreducible_pullback_equiv (exchangePlaneLocalLieEquiv (f.trans (Fin.castAddEmb m)) f)
          obtain ⟨v, hv, hH, hE₀, hE₁⟩ := hHighestVector
          obtain ⟨Φ, _, hΦ, hjΦ, _⟩ := hProjectedFrobeniusSection
          obtain ⟨K, hKTop, hKProj⟩ := hActualLowestComparison v hv
            (fun x y ↦ by
              simp only [ν, ← hθ.1, ← hθ.2]
              exact hH x y) hE₀ hE₁ Φ hΦ
          exact hOrderedLowestLift K j hKTop (fun u ↦ (hjΦ u).symm.trans (hKProj u))
        let ReturnToLowest (U : Type) [AddCommGroup U] [Module ℂ U]
            [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U] : Prop :=
          ∃ («ι» : U →ₗ⁅ℂ,exchangeLie⁆ (p₂ ⊗[ℂ] T)) (u : U),
            (∀ v : U, exchangeCompactCasimir v = cBottom • v) ∧
            exchangeTraceCoefficient (Ev.comp j) («ι» u) ≠ 0 ∧
            ProjectedLowestLift (L.comp «ι».toLinearMap)
        have hAdditionalComparison
            (hNot : ¬(θ 0 = max (lam (f 0)) (lam (f 1)) ∧ θ 1 = min (lam (f 0)) (lam (f 1)))) :
            ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U)
              (_ : LieRingModule exchangeLie U) (_ : LieModule ℂ exchangeLie U),
              ReturnToLowest U := by
          have hShape : ν 0 ≤ 1 ∧ ν 0 ≤ ν 1 ∧ θ 0 = ν 1 + 1 ∧ θ 1 = 1 - ν 0 := by
            dsimp only [ν, f] at hNot ⊢
            rcases hRows with ⟨hk₀, h⟩ | ⟨hk₀, h⟩ <;> rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
          obtain ⟨hk, hkl, hθ₀, hθ₁⟩ := hShape
          have hDegree (r : Fin 2) : «μ» (e (π r)) = ν r := by
            change lam (((π.toEmbedding.trans e).trans a.1.symm.toEmbedding) r) = lam (f r)
            rw [hπ]
          have hBottom : cBottom = (exchangeCasimir (ν 1 : ℝ) (ν 0 : ℝ) : ℂ) := by
            have h₀ := hDegree 0
            have h₁ := hDegree 1
            unfold cBottom
            rcases exchangePlanePerm_cases π with h | h
            · simp only [h, Equiv.refl_apply] at h₀ h₁
              rw [h₀, h₁, max_eq_right hkl, min_eq_left hkl]
            · simp only [h, Equiv.swap_apply_left, Equiv.swap_apply_right] at h₀ h₁
              rw [h₀, h₁, max_eq_left hkl, min_eq_right hkl]
          let scalar := (x (e 0) : ℂ) - (x (e 1) : ℂ) + (cBottom - cT) / 2
          have hScalar : scalar ≠ 0 :=
            hExchangeActualTransitionScalar hEnd θ (hRegular.resolve_left hNot)
          letI : LieModule.IsIrreducible ℂ l T := hIrred
          letI : Nontrivial T := LieModule.nontrivial_of_isIrreducible ℂ l T
          letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T R
          letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T R
          letI : LieModule.IsIrreducible ℂ exchangeLie T :=
            lieIrreducible_pullback_equiv (exchangePlaneLocalLieEquiv (f.trans (Fin.castAddEmb m)) f)
          obtain ⟨v, hv, hH, hE₀, hE₁⟩ := hHighestVector
          obtain ⟨Φ, ψ, _, hjΦ, hψ⟩ := hProjectedFrobeniusSection
          have returned := exchangeReturnCoefficient ν hk hkl π (Ev.comp j) scalar hScalar cBottom hBottom v hv
              (fun x y ↦ by
                simp only [← hθ₀, ← hθ₁]
                exact hH x y) hE₀ hE₁ Φ ψ hψ project hjΦ
          refine Exists.elim returned fun U hU ↦ ?_
          refine Exists.elim hU fun hAdd hU₁ ↦ ?_
          refine Exists.elim hU₁ fun hMod hU₂ ↦ ?_
          refine Exists.elim hU₂ fun hFin hU₃ ↦ ?_
          refine Exists.elim hU₃ fun hRing hU₄ ↦ ?_
          refine Exists.elim hU₄ fun hLie hU₅ ↦ ?_
          refine Exists.elim hU₅ fun hIrr hU₆ ↦ ?_
          refine Exists.elim hU₆ fun u huData ↦ ?_
          have hu := huData.1
          have huH := huData.2.1
          have huA := huData.2.2.1
          have huB := huData.2.2.2.1
          have hFibre := huData.2.2.2.2
          letI := hAdd
          letI := hMod
          letI := hFin
          letI := hRing
          letI := hLie
          letI := hIrr
          letI : Nontrivial U := nontrivial_of_ne u 0 hu
          letI : LieRingModule G U := LieRingModule.compLieHom U (exchangeIndependentModuleAction U)
          letI : LieModule ℂ G U := LieModule.compLieHom U (exchangeIndependentModuleAction U)
          refine Exists.elim hFibre fun Ψ' hΨData ↦ ?_
          have hΨ' := hΨData.1
          refine Exists.elim hΨData.2 fun J hJData ↦ ?_
          have hCasimirU := hJData.1
          have hTraceU := hJData.2.1
          have hTrace := hJData.2.2
          let D := LieModule.toEnd ℂ exchangeLie U
          let D' := D.comp (symplecticCoordinateLieEquiv π).symm.toLieHom
          obtain ⟨K, hKTop, hKProj⟩ := hActualLowestComparison u hu
            (fun x y ↦ by
              simp only [max_eq_right hkl, min_eq_left hkl]
              exact huH x y)
            huA huB Ψ' hΨ'
          let J₀ : U →ₗ[ℂ] (p₂ ⊗[ℂ] T) := by
            letI : LieRingModule exchangeLie U := LieRingModule.compLieHom U D'
            letI : LieModule ℂ exchangeLie U := LieModule.compLieHom U D'
            letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T Rordered
            letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T Rordered
            exact J.toLinearMap
          have hProj (z : U) : project (Ev (L (J₀ z))) = project (F₀ (K z)) := by
            letI : LieRingModule exchangeLie U := LieRingModule.compLieHom U D'
            letI : LieModule ℂ exchangeLie U := LieModule.compLieHom U D'
            letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T Rordered
            letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T Rordered
            exact (congrArg project (hReverseFormula cBottom J hCasimirU z)).trans
              ((map_smul project scalar _).trans ((hTrace z).trans (hKProj z)))
          have hLift := hOrderedLowestLift K (L.comp J₀) hKTop hProj
          exact ⟨U, hAdd, hMod, LieRingModule.compLieHom U D', LieModule.compLieHom U D',
            J, u, hCasimirU, hTraceU, hLift⟩
        by_cases hLowestType : θ 0 = max (lam (f 0)) (lam (f 1)) ∧
            θ 1 = min (lam (f 0)) (lam (f 1))
        · have hLow := hLowestLiftOfProjection j hJTop (hBottomComparison hLowestType)
          have h := hLiftKernel j hJ hLow hJKernel
          apply hJProjection
          ext u
          exact (congrArg (exchangeCoefficientPairProjection lam f) (h u)).trans (map_zero _)
        · obtain ⟨U, hAdd, hModule, hLieRing, hLieModule, hReturn⟩ :=
            hAdditionalComparison hLowestType
          letI := hAdd
          letI := hModule
          letI := hLieRing
          letI := hLieModule
          refine Exists.elim hReturn fun «ι» hι ↦ ?_
          refine Exists.elim hι fun u hu ↦ ?_
          have hCasimirU := hu.1
          have hTrace := hu.2.1
          have hProjected := hu.2.2
          have hLowest := hLowestLiftOfProjection (L.comp «ι».toLinearMap)
            (hReverseTop «ι» hCasimirU) hProjected
          have hNonzero := hAdditionalTestNonzero «ι» hCasimirU (hRegular.resolve_left hLowestType) u hTrace
          apply hNonzero
          exact hLiftKernel (L.comp «ι».toLinearMap)
            (fun X v ↦ (hLCompact X («ι» v)).trans (congrArg L («ι».map_lie X v).symm))
            hLowest (fun v ↦ hLKernel («ι» v)) u
  exact rationalMultiplicity_injective_of_regular_gallery
    (S := chamberFamily) (U := Fin τ.dim → ℂ) KS t.val galleryChamber hGalleryRegular
    hGalleryAdjacentDetecting hGalleryFirstExact hGalleryLastExact (hPositiveBackward t _)

end ClassicalFPP.SectionFive
