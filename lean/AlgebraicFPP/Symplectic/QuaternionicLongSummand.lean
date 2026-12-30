import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourProposition45Auxiliary
import AlgebraicFPP.Symplectic.ProjectedFrameLowest
import AlgebraicFPP.Symplectic.QuaternionicChamberLowest
import AlgebraicFPP.Symplectic.QuaternionicRayOpposite
import AlgebraicFPP.Symplectic.QuaternionicRayCompactIso
import AlgebraicFPP.Symplectic.QuaternionicRayPair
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

/-! Factorization of the long intertwiner on a selected summand.
The cocycle identity places its image in each intermediate standard module. -/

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

set_option Elab.async false in
set_option maxHeartbeats 1300000 in
theorem quaternionicSelectedLong_of_summand (s m : ℕ) (lam : Weight s)
    (F : QuaternionicDeformationParameters s m lam)
    (δ τ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s)) :
      let globalCoordinates := ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
      let chamberFamily := quaternionicChamberStandardFamily s m lam F.exponentsAt
      ∀ (KS : AlgebraicKnappSteinFamily chamberFamily)
      (positiveChamber leviOpposite : QuaternionicOrdinaryChamber s)
      (hPositiveBackward : ∀ (t : Ray) (b : QuaternionicOrdinaryChamber s),
          KS.regular t.val b (quaternionicOppositeChamber s positiveChamber))
      (hChamberLowestMultiplicity : ∀ (v : ℝ) (a : QuaternionicOrdinaryChamber s),
          letI := δ.action
          letI := (chamberFamily v a).coaction
          Module.finrank ℂ (TauCeti.Comodule.Hom ℂ globalCoordinates
            (Fin δ.dim → ℂ) (chamberFamily v a).V) = 1)
      (hinj : ∀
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
      )
      (hPositiveForward : ∀ (t : Ray) (b : QuaternionicOrdinaryChamber s),
        KS.regular t.val positiveChamber b)
      (S : Ray → Representations.{0}
        (originalQuaternionicSymplecticCartanPair (s + m) s).pairCoordinates)
      (i : ∀ t : Ray, S t ⟶ chamberFamily t.val positiveChamber)
      (p : ∀ t : Ray, chamberFamily t.val positiveChamber ⟶ S t)
      (hp : ∀ t, Function.Surjective (Representations.linearMap (p t)))
      (hSelectedLowest : ∀ t, (originalQuaternionicCompactWeightData (s + m) s).IsLowest
        (S t).coaction δ),
      let selectedNeutral := fun u : Ray ↦ i u ≫
        KS.operator u.val positiveChamber leviOpposite (hPositiveForward u leviOpposite)
      let selectedLong := fun u : Ray ↦ i u ≫
        KS.operator u.val positiveChamber (quaternionicOppositeChamber s positiveChamber)
          (hPositiveForward u _)
      ∀ (hRank : ∀ t, Module.finrank ℂ (QuaternionicRay.onMultiplicity τ.action
            (selectedNeutral t)).range =
          Module.finrank ℂ (QuaternionicRay.onMultiplicity τ.action (selectedNeutral v₀)).range)
        (hSelectedLongPositive : ∀ t, SectionThree.PositiveLanglandsImage
          (originalQuaternionicCompactWeightData (s + m) s) (selectedLong t)),
        Nonempty (QuaternionicSelectedLong s m lam F δ τ) := by
  intro globalCoordinates chamberFamily KS positiveChamber leviOpposite hPositiveBackward
  intro hChamberLowestMultiplicity hinj
  intro hPositiveForward S i p hp hSelectedLowest selectedNeutral selectedLong hRank hSelectedLongPositive
  have hred := quaternionicCompact_isLinearlyReductive (s + m) s
  proof_checkpoint "long: cocycle"
  have hLeviComplementFactorization (t : Ray) :
      KS.operator t.val positiveChamber (quaternionicOppositeChamber s positiveChamber)
          (hPositiveForward t _) =
        KS.operator t.val positiveChamber leviOpposite (hPositiveForward t _) ≫
          KS.operator t.val leviOpposite (quaternionicOppositeChamber s positiveChamber)
            (hPositiveBackward t _) :=
    KS.cocycle t.val positiveChamber leviOpposite (quaternionicOppositeChamber s positiveChamber)
      (hPositiveForward t _) (hPositiveBackward t _) (hPositiveForward t _)
  have hSelectedLongLowestNonzero (u : Ray) :
      QuaternionicRay.nonzero_on δ.action (selectedLong u) :=
    QuaternionicRay.nonzero_on_of_image hred δ.action (selectedLong u)
      ((hSelectedLongPositive u).retainsLowest δ (hSelectedLowest u))
  proof_checkpoint "long: hRootLowestNonzero"
  have hRootLowestNonzero (u : Ray) (a b : QuaternionicOrdinaryChamber s)
      (h : KS.regular u.val a b) :
      letI := δ.action
      letI := (chamberFamily u.val a).coaction
      letI := (chamberFamily u.val b).coaction
      ∃ f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily u.val a).V,
        (Representations.toComoduleHom (Representations.morphism_intertwines
          (KS.operator u.val a b h))).comp f ≠ 0 := by
    let fromPositive := KS.operator u.val positiveChamber a (hPositiveForward u a)
    let toOpposite := KS.operator u.val b (quaternionicOppositeChamber s positiveChamber)
      (hPositiveBackward u b)
    have hFactor : selectedLong u =
        i u ≫ fromPositive ≫ KS.operator u.val a b h ≫ toOpposite := by
      let z := quaternionicOppositeChamber s positiveChamber
      have hab := KS.cocycle u.val positiveChamber a b
        (hPositiveForward u a) h (hPositiveForward u b)
      have hbz := KS.cocycle u.val positiveChamber b z
        (hPositiveForward u b) (hPositiveBackward u b) (hPositiveForward u z)
      have hc :=
        hbz.trans ((congrArg (fun f : chamberFamily u.val positiveChamber ⟶
          chamberFamily u.val b ↦ f ≫ toOpposite) hab).trans
            (Category.assoc fromPositive (KS.operator u.val a b h) toOpposite))
      exact congrArg (fun f : chamberFamily u.val positiveChamber ⟶
        chamberFamily u.val z ↦ i u ≫ f) hc
    exact QuaternionicRay.nonzero_on_of_factorization δ.action (T := selectedLong u)
      (i u ≫ fromPositive) (KS.operator u.val a b h)
      toOpposite (by simpa only [Category.assoc] using hFactor) (hSelectedLongLowestNonzero u)
  proof_checkpoint "long: hLongConstituent"
  have hLongConstituent (u : Ray) (a : QuaternionicOrdinaryChamber s)
      (Y : Representations.{0}
        (originalQuaternionicSymplecticCartanPair (s + m) s).pairCoordinates)
      (hY : Y.IsIrreducible) (hsub : Representations.IsSubquotient Y (chamberFamily u.val a))
      (hocc : δ.Occurs Y.coaction) :
      Nonempty (Representations.intertwinerImage (selectedLong u) ≅ Y) := by
    let f := i u ≫
      KS.operator u.val positiveChamber a (hPositiveForward u a)
    let g := KS.operator u.val a (quaternionicOppositeChamber s positiveChamber)
      (hPositiveBackward u a)
    have he : selectedLong u = f ≫ g := by
      have hc := KS.cocycle u.val positiveChamber a
        (quaternionicOppositeChamber s positiveChamber)
        (hPositiveForward u a) (hPositiveBackward u a) (hPositiveForward u _)
      exact (congrArg (fun r : chamberFamily u.val positiveChamber ⟶
          chamberFamily u.val (quaternionicOppositeChamber s positiveChamber) ↦
        i u ≫ r) hc).trans
        (Category.assoc (i u)
          (KS.operator u.val positiveChamber a (hPositiveForward u a)) g).symm
    have hQsub := Representations.intertwinerImage_subquotient_of_factorization
      (selectedLong u) f g he
    exact Representations.nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
      (V := chamberFamily u.val a) (Y₁ := Representations.intertwinerImage (selectedLong u))
      (Y₂ := Y) (T := Fin δ.dim → ℂ)
      (quaternionicCompactProductAlgebraicPointsSeparate (s + m) s) hred
      (hSelectedLongPositive u).irreducible hY hQsub hsub δ.action δ.simple.2
      ((hSelectedLongPositive u).retainsLowest δ (hSelectedLowest u))
      hocc (hChamberLowestMultiplicity u.val a)
  proof_checkpoint "long: hRemainingDetectingInjective"
  have hRemainingDetectingInjective := hinj hRootLowestNonzero
  proof_checkpoint "long: hLong (t"
  have hLong (t : Ray) : selectedLong t = selectedNeutral t ≫
      KS.operator t.val leviOpposite (quaternionicOppositeChamber s positiveChamber)
        (hPositiveBackward t _) := by
    exact (congrArg (fun f : chamberFamily t.val positiveChamber ⟶
          chamberFamily t.val (quaternionicOppositeChamber s positiveChamber) ↦
        i t ≫ f) (hLeviComplementFactorization t)).trans
      (Category.assoc (i t)
        (KS.operator t.val positiveChamber leviOpposite (hPositiveForward t _))
        (KS.operator t.val leviOpposite (quaternionicOppositeChamber s positiveChamber)
          (hPositiveBackward t _))).symm
  exact ⟨{
    positive := positiveChamber
    middle := leviOpposite
    source := S
    projection := p
    onto := hp
    first := selectedNeutral
    last := fun t ↦ KS.operator t.val leviOpposite (quaternionicOppositeChamber s positiveChamber)
      (hPositiveBackward t _)
    long := selectedLong
    factor := hLong
    lowest := fun t ↦ hChamberLowestMultiplicity t.val positiveChamber
    identify := hLongConstituent
    rank_constant := hRank
    injective := hRemainingDetectingInjective }⟩

end ClassicalFPP.SectionFive
