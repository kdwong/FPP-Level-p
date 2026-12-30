import ClassicalFPP.SectionFourProposition45Auxiliary
import AlgebraicFPP.Symplectic.TwistedOccurrence
import AlgebraicFPP.HCRealPointHermitianPairForm
import AlgebraicFPP.Symplectic.Form
import AlgebraicFPP.Symplectic.QuaternionicLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFiveConclusion
import ClassicalFPP.SectionFourOriginalUnitaryPositivity
import ClassicalFPP.HarishChandraForms
import ClassicalFPP.LeviHighestWeightComparison

/-! A single normalization for the actual selected Siegel representation. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive
open ClassicalFPP.SectionFour

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "K[" r "," t "]" => quaternionicCompactProductCoordinateAlgebra r t
local notation "D[" r "," t "]" => originalQuaternionicCompactWeightData r t
local notation "P[" r "," t "]" => originalQuaternionicSymplecticCartanPair r t

private theorem untwist_isotypic
    {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
    {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
    {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
    (C : BottomLayerCartan D Q)
    (χ : PairCharacter Q.leviPair) (Y : Representations.{0} Q.leviPair)
    (τ δ : LeviCompactType B) (η : C.Weight)
    (hτ : C.IsLeviHighestWeight (characterTwistLeviType χ.value τ) η)
    (hδ : C.IsLeviHighestWeight δ η) :
    δ.isotypic (pairCharacterTwist χ Y).coaction ≤ τ.isotypic Y.coaction := by
  let T := characterTwistLeviType χ.value τ
  let _ := T.action
  let _ := δ.action
  obtain ⟨g, hg⟩ := C.exists_rationalEquiv_of_same_leviHighestWeight T.simple δ.simple η hτ hδ
  exact (leviCompactType_isotypic_le_of_type_surjection T δ (pairCharacterTwist χ Y)
    ⟨g.toLinearMap, hg⟩ g.surjective).trans
      (pairTwistLeviType_isotypic χ τ Y).le

section RealPoints
open CategoryTheory AlgebraicGeometry Scheme Langlands.AlgebraicGeometry RationalComodule
open scoped CategoryTheory.MonObj

local notation "R[" r "]" => quaternionicCompactCoordinateAlgebra r
local notation "G[" r "]" => Langlands.AlgebraicGeometry.points ℝ (Spec (CommRingCat.of R[r])) ℝ
private local instance (r : ℕ) : TopologicalSpace G[r] :=
  realPointsTopology (Spec (CommRingCat.of R[r]))
private local instance (r : ℕ) : IsTopologicalGroup G[r] :=
  realPoints_isTopologicalGroup (G := Spec (CommRingCat.of R[r]))
private local instance (r : ℕ) : T2Space G[r] :=
  realPoints_t2Space (Spec (CommRingCat.of R[r]))
private local instance (r : ℕ) : CompactSpace G[r] := compactSpace_quaternionicCompactRealPoints r

theorem quaternionic_positive_of_not_indefinite {p q : ℕ}
    {X : HC.{0} (quaternionicSymplecticPresentation p q).pair}
    (H : ABPTV.InvariantHermitianForm (quaternionicSymplecticPresentation p q) X) (hH : H.Nondegenerate)
    (hn : ¬ IndefiniteOn H.toForm (ABPTV.firstLevel (quaternionicSymplecticPresentation p q) (D[p,q]) X)) :
    ∃ B : ABPTV.InvariantHermitianForm (quaternionicSymplecticPresentation p q) X, B.Nondegenerate ∧ B.PositiveOnFirstNoncompactLevel (D[p,q]) := by
  let _ := Module.restrictScalars ℝ ℂ X.obj.V
  let _ := IsScalarTower.restrictScalars ℝ ℂ X.obj.V
  let _ : MeasurableSpace (G[p] × G[q]) := borel _
  let _ : BorelSpace (G[p] × G[q]) := ⟨rfl⟩
  let e (r : ℕ) (k : G[r]) := ((Spec.mapMulEquiv (R := ℝ) («S» := R[r]) (T := ℝ)).symm k).ofConv
  let ε := productPointHom R[p] R[q] (CompactRealPoints.pointHom R[p]) (CompactRealPoints.pointHom R[q])
  let k (x : G[p] × G[q]) := Algebra.TensorProduct.lift (e p x.1) (e q x.2) (fun _ _ ↦ Commute.all ..)
  have hk (x) : (ε x).ofConv = complexPoint K[p,q] (k x) :=
    productPointHom_real R[p] R[q] _ _ (e p) (e q) (fun _ ↦ rfl) (fun _ ↦ rfl) x.1 x.2
  have sep := (quaternionicCompactPair_real_points p q).1
  obtain ⟨a, ha, hp⟩ := H.firstNoncompactLevel_positive_after_rescaling ε sep k hk
    (continuous_productPointHom R[p] R[q] _ _ (CompactRealPoints.continuous_evaluation R[p])
      (CompactRealPoints.continuous_evaluation R[q])) hH (D[p,q]) hn
  let b := H.toPairForm X (originalQuaternionicSymplecticCartanPair_real p q)
    (fun x y h ↦ sep x y fun u ↦ by
      change (ε u).ofConv x = (ε u).ofConv y
      rw [hk]; exact h _)
  exact ⟨ABPTV.InvariantHermitianForm.ofPairForm X (originalQuaternionicSymplecticCartanPair_real p q)
    (pairFormRealScale b a), pairFormRealScale_nondegenerate b ha hH, hp⟩

end RealPoints

variable {p q : ℕ} (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)

  (X : HC.{0} (quaternionicSymplecticPresentation p q).pair)
  (μ : CompactType (quaternionicCompactProductCoordinateAlgebra p q)) (hX : (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).IsIrreducible)
  (hlow : (originalQuaternionicCompactWeightData p q).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction μ)
  (hμ : (originalQuaternionicCompactWeightData p q).IsHighestWeight μ
    (originalQuaternionicRowWeight p q α β))
  (h23 : ABPTV.Theorem23Statement (originalQuaternionicSymplecticCartanPair p q))
  (i₀ : Fin p ⊕ Fin q)

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
local notation "A" => quaternionicSiegelCompactLeviCoordinateAlgebra p q
private local instance : CommRing A := inferInstance
private local instance : HopfAlgebra ℂ A := inferInstance
local notation "Q" => quaternionicSiegelProperParabolic p q α β hα hβ i₀
local notation "L" => quaternionicSiegelBottomLayerCartan α β hα hβ i₀
local notation "Γ" => quaternionicSiegelUnitaryConjugation p q α β hα hβ i₀
local notation "χ" => (Q).determinantPairCharacter
local notation "I" => quaternionicSiegelBottomLayerInput α β hα hβ i₀ X μ hX hlow hμ
local notation "Z" => (I).selectedLevi h23
local notation "T" => pairCharacterTwist (χ) (Z).inducing
local notation "Y" => quaternionicSelectedTwistedSiegelModule α β hα hβ i₀ X μ hX hlow hμ h23
local notation "ν" => quaternionicUnitaryWeight α β
local notation "λ₀" => quaternionicUnitaryCoordinateWeight p q (ν)

theorem siegel_lowest :
    (L).IsLeviLowest (T) (characterTwistLeviType (χ).value (Z).lowestType) (λ₀) := by
  simpa only [quaternionicUnitaryCoordinateWeight, quaternionicUnitaryWeight, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one, Nat.cast_add, Nat.cast_one, add_assoc] using
    quaternionicSelectedSiegel_twisted_lowest α β hα hβ i₀ X μ hX hlow hμ h23

set_option maxHeartbeats 6500000 in
/-- The real scale is chosen before the unitary compact type and applies
on its entire isotypic space. -/
theorem siegel_normalization (H : ABPTV.InvariantHermitianForm (quaternionicSymplecticPresentation p q) X) (hH : H.Nondegenerate)
    (hn : ¬IndefiniteOn H.toForm (ABPTV.firstLevel (quaternionicSymplecticPresentation p q) (D[p,q]) X)) :
    ∃ (b : (Z).LeviForm) (K : (Y).InvariantHermitianForm Γ),
      b.toForm.Nondegenerate ∧ K.toForm = b.toForm ∧
      ∀ (θ : CompactType (CompactUnitaryFactorAlgebra p q)),
        (compactUnitaryFactorCoordinates p q).HasHighestWeight θ (ν) →
        ∀ x ∈ θ.isotypic (Y).coaction, x ≠ 0 → 0 < (K.toForm x x).re := by
  proof_checkpoint "Siegel: positive"
  refine (quaternionic_positive_of_not_indefinite H hH hn).elim fun B hB ↦ ?_
  proof_checkpoint "Siegel: hermitian"
  refine (((I).selectedLevi_hermiticity h23).mp ⟨H, hH⟩).elim fun f hf ↦ ?_
  proof_checkpoint "Siegel: scale"
  refine (selectedLevi_lowest_isotypics_positive_scale (I) h23 B hB.1 hB.2 f hf).elim
    fun r hr ↦ ?_
  proof_checkpoint "Siegel: unitary"
  refine (exists_quaternionicSelectedTwistedSiegel_form α β hα hβ i₀ X μ hX hlow hμ h23
    (pairFormRealScale f r)).elim fun K he ↦ ?_
  refine ⟨pairFormRealScale f r, K, pairFormRealScale_nondegenerate f hr.1 hf, he, ?_⟩
  proof_checkpoint "Siegel: dominance"
  have dom := (congrArg (L).compactDominant (Z).weight_shift).mp (I).dominant
  intro θ hw x hx hne
  proof_checkpoint "Siegel: form"
  have eq := LinearMap.congr_fun (LinearMap.congr_fun he x) x
  refine lt_of_lt_of_eq ?_ (congrArg Complex.re eq.symm)
  refine hr.2 _ _ (Z).lowest dom x ?_ hne
  proof_checkpoint "Siegel: untwist"
  refine untwist_isotypic (L) (χ) (Z).inducing (Z).lowestType (quaternionicSiegelLeviType p q θ)
    (λ₀) (siegel_lowest α β hα hβ X μ hX hlow hμ h23 i₀).2.1
    (quaternionicSiegelLeviType_highest p q α β hα hβ i₀ (L) θ _ hw) ?_
  proof_checkpoint "Siegel: isotypic"
  exact (quaternionicSiegelLeviType_isotypic p q α β hα hβ i₀ θ (T)).ge hx

end ClassicalFPP.SectionFive
