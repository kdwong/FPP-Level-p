import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.QuaternionicRayMultiplicity
import ClassicalFPP.SectionFourProposition45Auxiliary
import AlgebraicFPP.Symplectic.QuaternionicImageForm
import AlgebraicFPP.Symplectic.SelectedImageForm
import AlgebraicFPP.Symplectic.QuaternionicSelectedLong
import AlgebraicFPP.Symplectic.QuaternionicPair
import AlgebraicFPP.Symplectic.QuaternionicPairing
import AlgebraicFPP.Symplectic.QuotientPairingForm
import AlgebraicFPP.Symplectic.ImageLowestForm
import ClassicalFPP.SectionFiveQuaternionicSelectedDeformation
import ClassicalFPP.SectionFiveQuaternionicMovingActionCore
import ClassicalFPP.SectionFiveInductionMultiplicity
import ClassicalFPP.SectionFiveExchangeSignedDegree
import ClassicalFPP.SectionFiveQuaternionicOrdinaryFiniteMultiplicity
import ClassicalFPP.SectionThreeSelectedQuotientForm

/-! Invariant forms, lowest types and dimensions for the selected quotient in Proposition 5.3. -/


noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open AlgebraicGeometry Scheme Langlands.AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj BigOperators Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
  TauCeti.GeneralLinear.coordinateHopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicChamberStandardFamily quaternionicChamberStandardModule
set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicResidualOrdinaryStandardModule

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


private theorem image_of_surjection {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] {X S Y V J : Representations.{0} P}
    (p : X ⟶ S) (b : S ⟶ Y) (e : Y ≅ V)
    (hp : Function.Surjective (Representations.linearMap p))
    (hb : Nonempty (Representations.intertwinerImage b ≅ J)) :
    ∃ a : X ⟶ V, Nonempty (Representations.intertwinerImage a ≅ J) := by
  let i := Classical.choose (Representations.exists_intertwinerImageIso_of_factorization
    p b e.hom hp ((Representations.forgetLinear.mapIso e).toLinearEquiv.injective))
  exact ⟨p ≫ b ≫ e.hom, ⟨i ≪≫ Classical.choice hb⟩⟩

set_option Elab.async false in
set_option maxHeartbeats 3750000 in
private theorem quaternionicResidualSelectedFamily_of_long_succ
    (n m : ℕ) (lam : Weight (n + 1)) (hlam : Antitone lam)
    (F : QuaternionicDeformationParameters (n + 1) m lam) (hs : 0 < (n + 1))
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra ((n + 1) + m) (n + 1)))
    (hδ : (originalQuaternionicCompactWeightData ((n + 1) + m) (n + 1)).IsHighestWeight δ
      (originalQuaternionicRowWeight ((n + 1) + m) (n + 1) (0 : Weight ((n + 1) + m)) lam))
    (hlong : ∀ (σ : Fin (n + 1) ⊕ Fin (n + 1))
      (hAdmissible : Antitone (minusculeShift lam σ) ∧ ∀ i, 0 ≤ minusculeShift lam σ i)
      (hDetectingShiftCases : (minusculeShiftDegree σ = -1 ∧ ∃ i ∈ F.moving, lam i = 1) ∨
        (minusculeShiftDegree σ = 1 ∧ ∀ i ∈ F.moving, lam i = 0))
      (τ : CompactType (quaternionicCompactProductCoordinateAlgebra ((n + 1) + m) (n + 1)))
      (hτweight : (originalQuaternionicCompactWeightData ((n + 1) + m) (n + 1)).IsHighestWeight τ
        (originalQuaternionicCompactWeightEquiv ((n + 1) + m) (n + 1)
          (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin ((n + 1) + m))),
            minusculeRowWeight (fun j ↦ (lam j : ℂ)) + minusculeSignedWeight σ))),
      Nonempty (QuaternionicSelectedLong (n + 1) m lam F δ τ)) :
    ∃ (σ : Fin (n + 1) ⊕ Fin (n + 1))
      (τ : CompactType (quaternionicCompactProductCoordinateAlgebra ((n + 1) + m) (n + 1))),
      ((∃ R, σ = .inr R ∧ lam R = 1 ∧ ∀ j, R < j → lam j ≠ 1) ∨
       (∃ R, σ = .inl R ∧ lam R = 0 ∧ ∀ j, j < R → lam j ≠ 0)) ∧
      (originalQuaternionicCompactWeightData ((n + 1) + m) (n + 1)).IsHighestWeight τ
        (originalQuaternionicCompactWeightEquiv ((n + 1) + m) (n + 1)
          (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin ((n + 1) + m))),
           minusculeRowWeight (fun j ↦ (lam j : ℂ)) + minusculeSignedWeight σ)) ∧
      (originalQuaternionicCompactWeightData ((n + 1) + m) (n + 1)).IsNeighbor δ τ ∧
      Nonempty (QuaternionicSelectedDeformation (n + 1) m lam F δ τ) := by
  classical
  proof_checkpoint "deformation: positive rank"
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
  proof_checkpoint "deformation: have hChoice :"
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
    refine (hlong σ hAdmissible hDetectingShiftCases τ hτweight).elim fun R ↦ ?_
    let positiveChamber := R.positive
    let globalCoordinates := ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1)
    let T v := quaternionicResidualOrdinaryStandardModule (n + 1) m lam (F.exponentsAt v)
    let g₀ := quaternionicSymplecticRealLie (signaturePlaneSign (Fin (n + 1 + m)) (Fin (n + 1)))
    let g := ℂ ⊗[ℝ] g₀
    let κ := productPointHom R[n + 1 + m] R[n + 1]
      (CompactRealPoints.pointHom R[n + 1 + m]) (CompactRealPoints.pointHom R[n + 1])
    let ρ := (pointRepresentation (T 0).coaction).comp κ
    let «μ» := (pointRepresentation δ.action).comp κ
    let ν := (pointRepresentation τ.action).comp κ
    let «γ» t := (pointRepresentation (J t).coaction).comp κ
    proof_checkpoint "deformation: have hsep :"
    have hsep : SeparatingPointFamily (B := ℂ ⊗[ℝ] (R[n + 1 + m] ⊗[ℝ] R[n + 1])) (fun k ↦ (κ k).ofConv) :=
      (quaternionicCompactPair_real_points (n + 1 + m) (n + 1)).1
    have hcont : ∀ a, Continuous (fun k ↦ (κ k).ofConv a) :=
      continuous_productPointHom R[n + 1 + m] R[n + 1] _ _
        (CompactRealPoints.continuous_evaluation R[n + 1 + m])
        (CompactRealPoints.continuous_evaluation R[n + 1])
    have hred := quaternionicCompact_isLinearlyReductive (n + 1 + m) (n + 1)
    have hCompactSemisimple {V : Type} [AddCommGroup V] [Module ℂ V]
        (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] (R[n + 1 + m] ⊗[ℝ] R[n + 1])) V) :=
      @restriction_semisimple (ℂ ⊗[ℝ] (R[n + 1 + m] ⊗[ℝ] R[n + 1])) V _ _ _ _
        (K[n + 1 + m] × K[n + 1]) _ κ hsep hred c
    letI := hCompactSemisimple (T 0).coaction
    letI := @restriction_irreducible (ℂ ⊗[ℝ] (R[n + 1 + m] ⊗[ℝ] R[n + 1])) (Fin δ.dim → ℂ) _ _ _ _ (K[n + 1 + m] × K[n + 1]) _ κ hsep δ.action δ.simple
    letI := @restriction_irreducible (ℂ ⊗[ℝ] (R[n + 1 + m] ⊗[ℝ] R[n + 1])) (Fin τ.dim → ℂ) _ _ _ _ (K[n + 1 + m] × K[n + 1]) _ κ hsep τ.action τ.simple
    proof_checkpoint "deformation: obtain ⟨pμ"
    obtain ⟨pμ, hpμ, hiμ, hposμ⟩ :=
      exists_positive_invariant_form_of_compactPoints κ hcont δ.action
    obtain ⟨pν, hpν, hiν, hposν⟩ :=
      exists_positive_invariant_form_of_compactPoints κ hcont τ.action
    let chamberFamily := quaternionicChamberStandardFamily (n + 1) m lam F.exponentsAt
    proof_checkpoint "deformation: have hIdentity"
    have hIdentity (v : ℝ) : chamberFamily v (quaternionicIdentityChamber (n + 1)) = T v := by
      have hx : quaternionicChamberExponents (quaternionicIdentityChamber (n + 1)) (F.exponentsAt v) =
          F.exponentsAt v := by
        funext i
        simp [quaternionicIdentityChamber, quaternionicChamberExponents]
      exact congrArg (quaternionicResidualOrdinaryStandardModule (n + 1) m lam) hx
    have hSelectedLongImageIso (u : Ray) :
        Nonempty (Representations.intertwinerImage (R.long u) ≅ J u.val) :=
      R.identify u (quaternionicIdentityChamber (n + 1)) (J u.val) (hJ u.val).1
        ((congrArg (Representations.IsSubquotient (J u.val)) (hIdentity u.val)).mpr
          (hJ u.val).2.2.1)
        (hJ u.val).2.2.2.1
    have hPositiveImage (t : Ray) :
        let a := positiveChamber
        let X := chamberFamily t.val a
        let degrees := quaternionicChamberDegrees a lam
        let c := quaternionicChamberExponents a (F.exponentsAt t.val)
        let Yopp := quaternionicResidualOrdinaryStandardModule (n + 1) m degrees (-c)
        ∃ A : X ⟶ Yopp, Nonempty (Representations.intertwinerImage A ≅ J t.val) := by
      intro a X degrees c Yopp
      have hneg : quaternionicChamberExponents (quaternionicOppositeChamber (n + 1) a)
          (F.exponentsAt t.val) = -c := by
        funext j
        simp only [quaternionicOppositeChamber, quaternionicChamberExponents, c,
          Pi.neg_apply, Units.val_neg, Int.cast_neg, neg_mul]
      have hOpposite : chamberFamily t.val (quaternionicOppositeChamber (n + 1) a) = Yopp :=
        congrArg (quaternionicResidualOrdinaryStandardModule (n + 1) m degrees) hneg
      exact image_of_surjection (R.projection t) (R.long t) (eqToIso hOpposite)
        (R.onto t) (hSelectedLongImageIso t)
    proof_checkpoint "deformation: have hDomains"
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
    proof_checkpoint "deformation: have hPointOccurs"
    have hPointOccurs (t : Ray) : Occurs «μ» («γ» t.val) := by
      obtain ⟨f, hf⟩ := (hJ t.val).2.2.2.1
      let fK := restrictionHomEquiv κ hsep δ.action (J t.val).coaction f
      refine ⟨fK, ?_⟩
      intro hz
      exact hf (congrArg Representation.IntertwiningMap.toLinearMap hz)
    proof_checkpoint "deformation: have hHermitian"
    have hHermitian (t : Ray) :
        ∃ H : (J t.val).V →ₗ⋆[ℂ] (J t.val).V →ₗ[ℂ] ℂ,
          H.IsSymm ∧ H.Nondegenerate ∧
          (∀ k z z', H («γ» t.val k z) («γ» t.val k z') = H z z') ∧
          ∀ C z z', H (lift ℂ (J t.val).action C z) z' =
            H z (lift ℂ (J t.val).action (complexEnvelopingAdjoint g₀ C) z') := by
      exact quaternionic_selected_image_form (n + 1) m
        (quaternionicChamberDegrees positiveChamber lam)
        (quaternionicChamberExponents positiveChamber (F.exponentsAt t.val))
        δ (J t.val) (R.lowest t) (hJ t.val).1 (hPointOccurs t) (hPositiveImage t)
    proof_checkpoint "deformation: have hPointwise"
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
      exact QuaternionicRay.normalized_image (K := K[n + 1 + m] × K[n + 1]) (L := g₀) (D := Fin δ.dim → ℂ)
        (V := (T 0).V) (W := (J t.val).V) «μ» ρ («γ» t.val) (J t.val).action
        hMultiplicity B hBsymm hBpositive hBinvariant (N t) (q t) (hSurjective t)
        (hU t) (hPointOccurs t) (hHermitian t)
    proof_checkpoint "deformation: have hDetectingFinite"
    have hDetectingFinite : FiniteDimensional ℂ (Representation.IntertwiningMap ν ρ) :=
      quaternionic_finite_at_compact (n + 1) m lam (F.exponentsAt 0)
        (K := K[n + 1 + m] × K[n + 1]) κ hsep τ
    proof_checkpoint "deformation: let H ("
    let H (t : Ray) : (J t.val).V →ₗ⋆[ℂ] (J t.val).V →ₗ[ℂ] ℂ :=
      Classical.choose (hPointwise t)
    have hH (t : Ray) := Classical.choose_spec (hPointwise t)
    proof_checkpoint "deformation: have hSelectedDimensionFormula"
    have hSelectedDimensionFormula (t : Ray) :
        FiniteDimensional ℂ (isotypic ν («γ» t.val)) ∧
        Module.finrank ℂ (isotypic ν («γ» t.val)) =
          Module.finrank ℂ (QuaternionicRay.onMultiplicity τ.action (R.first v₀)).range *
            Module.finrank ℂ (Fin τ.dim → ℂ) := by
      let V := R.source t
      letI : IsSemisimpleRepresentation ((pointRepresentation V.coaction).comp κ) :=
        hCompactSemisimple V.coaction
      have hdim := compactImageDimension κ hsep τ.action V _ _ (J t.val)
        (R.long t) (R.first t) (R.last t) (R.factor t) (Classical.choice (hSelectedLongImageIso t))
        (R.injective t) ((hJ t.val).2.1 τ.dim τ.action τ.simple)
      exact ⟨hdim.1, hdim.2.trans (congrArg (fun n : ℕ ↦ n * Module.finrank ℂ (Fin τ.dim → ℂ))
        (R.rank_constant t))⟩
    proof_checkpoint "deformation: refine ⟨{"
    refine ⟨{
      action := fun t ↦ π t.val
      transport := fun t ↦ E t.val
      transport_compact := fun t ↦ hE t.val
      transport_action := fun t ↦ hπ t.val
      affine := fun t ↦ hAffine t.val
      source_semisimple := inferInstance
      lowest_irreducible := inferInstance
      detecting_irreducible := inferInstance
      detecting_finite := hDetectingFinite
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
      selected_unique_chamber := fun t a Y hY hsub hocc ↦
        ⟨(Classical.choice (hSelectedLongImageIso t)).symm.trans
          (Classical.choice (R.identify t a Y hY hsub hocc))⟩
      selected_semisimple := fun t ↦ hCompactSemisimple (J t.val).coaction
      selected_simple := fun t ↦ SectionThree.isSimpleModule_of_irreducible_pair
        (J t.val) κ hsep (hJ t.val).1
      selected_covariance := fun t k X z ↦
        Representations.atPoint_action (J t.val) (κ k).ofConv X z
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
      dimension := Module.finrank ℂ (QuaternionicRay.onMultiplicity τ.action (R.first v₀)).range *
        Module.finrank ℂ (Fin τ.dim → ℂ)
      dimension_constant := hSelectedDimensionFormula
      real_direction := Y
      lowest_vector := u
      detecting_vector := detectingVector
      detects := hDetects }⟩
  proof_checkpoint "deformation: exact ⟨σ, τ, hChoice"
  exact ⟨σ, τ, hChoice.1, hτweight, hτneighbor, hSelected⟩

/-- The long operators determine the same simple quotient in every chamber.
Their factorizations give constant dimension of the detecting type. -/
theorem quaternionicResidualSelectedFamily_of_long
    (s m : ℕ) (lam : Weight s) (hlam : Antitone lam)
    (F : QuaternionicDeformationParameters s m lam) (hs : 0 < s)
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (hδ : (originalQuaternionicCompactWeightData (s + m) s).IsHighestWeight δ
      (originalQuaternionicRowWeight (s + m) s (0 : Weight (s + m)) lam))
    (hlong : ∀ (σ : Fin s ⊕ Fin s)
      (hAdmissible : Antitone (minusculeShift lam σ) ∧ ∀ i, 0 ≤ minusculeShift lam σ i)
      (hDetectingShiftCases : (minusculeShiftDegree σ = -1 ∧ ∃ i ∈ F.moving, lam i = 1) ∨
        (minusculeShiftDegree σ = 1 ∧ ∀ i ∈ F.moving, lam i = 0))
      (τ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
      (hτweight : (originalQuaternionicCompactWeightData (s + m) s).IsHighestWeight τ
        (originalQuaternionicCompactWeightEquiv (s + m) s
          (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin (s + m))),
            minusculeRowWeight (fun j ↦ (lam j : ℂ)) + minusculeSignedWeight σ))),
      Nonempty (QuaternionicSelectedLong s m lam F δ τ)) :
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
  cases s with
  | zero => exact False.elim ((Nat.lt_irrefl 0) hs)
  | succ n => exact quaternionicResidualSelectedFamily_of_long_succ n m lam hlam F hs δ hδ hlong

end ClassicalFPP.SectionFive
