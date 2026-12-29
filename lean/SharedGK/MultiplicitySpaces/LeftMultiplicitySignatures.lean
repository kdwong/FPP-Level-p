import SharedGK.BottomLayer.LeftCorrespondence
import SharedGK.MultiplicitySpaces.MultiplicityDimension
import SharedGK.MultiplicitySpaces.MultiplicityVectors
import AlgebraicFPP.HCMultiplicitySignatures

/-! Theorem 2.3 on the spaces of compact intertwiners, with left induction. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open Representation.IntertwiningMap (toLinearMapl)
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (C : BottomLayerCartan D Q)

local notation "H" => ambient P C.ambient_isLinearlyReductive
local notation "J" => levi Q C.levi_isLinearlyReductive
local notation "R" => ambientPresentation P C.ambient_isLinearlyReductive
local notation "L" => leviPresentation Q C.levi_isLinearlyReductive
local notation "𝓛" => leftInduction Q C.ambient_isLinearlyReductive C.levi_isLinearlyReductive Q.degree
local notation "𝓡" => rightInduction Q C.ambient_isLinearlyReductive C.levi_isLinearlyReductive Q.degree

/-- Equation (1) uses the intertwiners for the actual compact actions.
The same Levi form works for the prescribed type and all dominant shifts. -/
def MultiplicitySignatureInclusion (Y : HC.{0} H) (W : HC.{0} J)
    (μ ξ : C.Weight) (I : Submodule ℂ Y.obj.V) : Prop :=
  ∀ h : Y.obj.V →ₗ⋆[ℂ] Y.obj.V →ₗ[ℂ] ℂ, JointForm (P := P) R (ambientJoint C Y) h →
    ∃ b : W.obj.V →ₗ⋆[ℂ] W.obj.V →ₗ[ℂ] ℂ, IsLeviForm C W.obj b ∧
      ∀ (τ : LeviCompactType B) (Δ : C.Weight),
        W.obj.toJointRepresentation.ContainsType ((L).action τ.action) →
        C.IsLeviHighestWeight τ (ξ + Δ) → C.compactDominant (μ + Δ) →
        (∃ σ : CompactType A₀, D.IsHighestWeight σ (μ + Δ) ∧
          Y.obj.toJointRepresentation.ContainsType ((R).action σ.action)) ∧
        ∀ σ : CompactType A₀, D.IsHighestWeight σ (μ + Δ) →
          MultiplicityInequalities (toLinearMapl ((L).action τ.action) W.obj.compactAction)
            (toLinearMapl ((R).action σ.action) Y.obj.compactAction) b h I

/-- The rational description of the pairing yields the two indices on the
spaces of intertwiners of the algebraic compact groups. -/
theorem inequalities_of_rational_pairing (Y : HC.{0} H) (W : HC.{0} J)
    (τ : LeviCompactType B) (σ : CompactType A₀) (I : Submodule ℂ Y.obj.V)
    (b : W.obj.V →ₗ⋆[ℂ] W.obj.V →ₗ[ℂ] ℂ) (h : Y.obj.V →ₗ⋆[ℂ] Y.obj.V →ₗ[ℂ] ℂ)
    (hb : b.IsSymm) (hh : h.IsSymm) :
    letI := ambientPresentation P C.ambient_isLinearlyReductive
    letI := restrictedPresentation Q C.levi_isLinearlyReductive
    let E := typeEvaluation τ.action (Representations.coaction (P := Q.leviPair) W.obj)
    let F := typeEvaluation σ.action (Representations.coaction (P := P.pairCoordinates) Y.obj)
    MultiplicityTransfer E F b h I → (∃ n, IsMultiplicityForm F h n) →
      MultiplicityInequalities (toLinearMapl ((L).action τ.action) W.obj.compactAction)
        (toLinearMapl ((R).action σ.action) Y.obj.compactAction) b h I := by
  letI := ambientPresentation P C.ambient_isLinearlyReductive
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  intro E F t hn
  obtain ⟨n, hn⟩ := hn
  obtain ⟨e, he⟩ := exists_copy_equiv (P := Q.leviPair) (L) W.obj τ.action
  obtain ⟨f, hf⟩ := exists_copy_equiv (P := P.pairCoordinates) (R) Y.obj σ.action
  letI : Nontrivial (Fin τ.dim → ℂ) := τ.simple.1
  letI : Nontrivial (Fin σ.dim → ℂ) := σ.simple.1
  letI := finite_compact_copies (P := P.pairCoordinates) (R) σ.action Y
  let E' := toLinearMapl ((L).action τ.action) W.obj.compactAction
  let F' := toLinearMapl ((R).action σ.action) Y.obj.compactAction
  have t' := t.reindex (E' := E') (F' := F') e f he hf
  exact t'.inequalities hb hh ⟨_, hn.reindex (E' := F') f hf⟩

/-- Simultaneous normalization for the selected datum. The compact groups are
those of the given Harish–Chandra pairs. -/
theorem multiplicities_of_datum (Y : HC.{0} H) (δ : CompactType A₀) (μ a : C.Weight)
    (T : PresentationDatum C Y μ a)
    (hs : Simple Y) (hl : D.IsLowestJoint R Y.obj.toJointRepresentation δ)
    (hw : D.IsHighestWeight δ μ) (ha : C.IsLambdaA μ a) (hq : C.ContainsLambdaAParabolic a) :
    letI := ambientPresentation P C.ambient_isLinearlyReductive
    letI := restrictedPresentation Q C.levi_isLinearlyReductive
    T.HermiticityPreserved → T.HasBottomLayerSignatures →
    (∀ U : Representations.{0} P.pairCoordinates, U.IsIrreducible →
      Representations.IsSubquotient U (Q.rightCohomologicalInduction Q.degree T.inducing) →
      δ.Occurs U.coaction → Nonempty (Y.obj ≅ U)) →
    MultiplicitySignatureInclusion C Y (realizeLevi C T.inducing T.harishChandra) μ
      T.lowestWeight (T.realization.bottomLayerImage C.ambientPoints C.leviPoints) := by
  letI := ambientPresentation P C.ambient_isLinearlyReductive
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  letI : Module ℝ Y.obj.V := Module.restrictScalars ℝ ℂ Y.obj.V
  letI : IsScalarTower ℝ ℂ Y.obj.V := IsScalarTower.restrictScalars ℝ ℂ Y.obj.V
  intro herm sig hsel h hh
  obtain ⟨_, hi, hn⟩ := hh
  let F := (invariantFormEquiv (P := P) (R) Y).symm ⟨h, hi⟩
  have hF : F.Nondegenerate := hn
  obtain ⟨b, hb⟩ := herm.mp ⟨F, hF⟩
  let G := inCoordinates (P := P.pairCoordinates) (R) Y
  have hG := (inCoordinates_simple (P := P.pairCoordinates) (R) Y).mp hs
  obtain ⟨Eₐ⟩ := RationalComodule.nonempty_finiteCoalgebraDecomposition C.ambientPoints
    C.ambient_isLinearlyReductive
  obtain ⟨Eₗ⟩ := RationalComodule.nonempty_finiteCoalgebraDecomposition C.leviPoints
    C.levi_isLinearlyReductive
  obtain ⟨c, hc, ht⟩ := T.normalize_multiplicity_pairing Eₐ Eₗ δ hG
    ((D.lowest_joint_iff G δ).mp hl) hw ha hq hsel b hb F hF
  obtain ⟨_, _, hocc⟩ := sig F b hF hb
  have hlevi := IsLeviForm.real_smul C T.inducing
    ((isLeviForm_iff C T.inducing b.toForm).mpr ⟨b, rfl, hb⟩) hc
  refine ⟨(c : ℂ) • b.toForm, hlevi, ?_⟩
  intro τ Δ ho hτ hd
  have ho' := (LeviCompactType.occurs_iff_containsType (P := Q.leviPair) τ T.inducing).mpr ho
  obtain ⟨σ, hσ, hσocc⟩ := (hocc τ Δ ho' hτ hd).1
  refine ⟨⟨σ, hσ, (σ.occurs_on_hc (P := P) Y).mp hσocc⟩, ?_⟩
  intro κ hκ
  obtain ⟨t, hform⟩ := ht τ Δ ho' hτ hd κ hκ
  exact inequalities_of_rational_pairing C Y (realizeLevi C T.inducing T.harishChandra)
    τ κ _ _ h hlevi.1 F.property.1 t hform

/-- The unique inducing object and the unique simple constituent do not
depend on the presentation of the selected quotient. -/
theorem unique_of_left_correspondence (Y : HC.{0} H) (δ : CompactType A₀)
    (μ a : C.Weight) (h : SelectedLeft C Y δ μ a) (W : HC.{0} J)
    (hw : CorrespondsLeft C Y W μ a) :
    (∀ V : HC.{0} J, CorrespondsLeft C Y V μ a → Nonempty (W ≅ V)) ∧
    ∀ U : GK.{0} H, Simple U → U.IsSubquotient ((𝓛).obj W.obj) →
      U.toJointRepresentation.ContainsType ((R).action δ.action) → Nonempty (Y.obj ≅ U) := by
  obtain ⟨V, _, _, _, _, _, _, _, _, _, _, _, _, hi, hu⟩ := h
  obtain ⟨e⟩ := hi W hw
  refine ⟨fun V' hv ↦ (hi V' hv).map (fun f ↦ e.symm ≪≫ f), ?_⟩
  rintro U hs ⟨S, i, q, hmono, hepi⟩ ho
  let g : W.obj ≅ V.obj := (harishChandra J).ι.mapIso e.symm
  let f := (𝓛).mapIso g
  letI := hmono
  exact hu U hs ⟨S, i ≫ f.hom, q, mono_comp _ _, hepi⟩ ho

/-- The complete conclusion for left induction. Both comparisons take place
in the image of the same compact layer in the same selected quotient. -/
def SelectedLeftWithMultiplicities (Y : HC.{0} H) (δ : CompactType A₀) (μ a : C.Weight) : Prop :=
  ∃ W : HC.{0} J, Simple W ∧
    ∃ (ξ : C.Weight) (lam : Module.Dual ℂ Q.C.h) (N : GK.{0} H)
      (k : N ⟶ (𝓛).obj W.obj) (p : N ⟶ Y.obj),
      Mono k ∧ Epi p ∧ WeightIdentities C Y W μ a ξ lam ∧
      LowestCorrespondence C Y W (leftImageInQuotient C W.obj k p) ∧
      HermitianCorrespondence C Y W ∧
      SignatureInclusion C Y W μ ξ (leftImageInQuotient C W.obj k p) ∧
      MultiplicitySignatureInclusion C Y W μ ξ (leftImageInQuotient C W.obj k p) ∧
      (∀ W' : HC.{0} J, CorrespondsLeft C Y W' μ a → Nonempty (W ≅ W')) ∧
      ∀ U : GK.{0} H, Simple U → U.IsSubquotient ((𝓛).obj W.obj) →
        U.toJointRepresentation.ContainsType ((R).action δ.action) → Nonempty (Y.obj ≅ U)

set_option maxHeartbeats 1600000 in
/-- Choose the datum before choosing any form. The equality of the bottom
images transfers all multiplicity forms to the same left realization. -/
theorem selectedLeftWithMultiplicities (Y : HC.{0} H) (δ : CompactType A₀) (μ a : C.Weight)
    (hs : Simple Y) (hl : D.IsLowestJoint R Y.obj.toJointRepresentation δ)
    (hw : D.IsHighestWeight δ μ) (ha : C.IsLambdaA μ a) (hq : C.ContainsLambdaAParabolic a)
    (hleft : SelectedLeft C Y δ μ a) : SelectedLeftWithMultiplicities C Y δ μ a := by
  letI := ambientPresentation P C.ambient_isLinearlyReductive
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  let G := inCoordinates (P := P.pairCoordinates) (R) Y
  have hG := (inCoordinates_simple (P := P.pairCoordinates) (R) Y).mp hs
  obtain ⟨T, hherm, hsig, _, hsel⟩ := (ABPTV.theorem23 P).1 B Y D Q C δ μ a hG
    ((D.lowest_joint_iff G δ).mp hl) hw ha hq
  let W := realizeLevi C T.inducing T.harishChandra
  have hW : Simple W := (HC.simple_iff _).mpr
    ((GK.simple_iff _).mpr (T.inducing.simple_iff.mp T.irreducible))
  let i := selectedInclusion C (X := Y) (Z := T.inducing) T.realization
  let q := selectedQuotient C (X := Y) (Z := T.inducing) T.realization
  have hI : imageInQuotient C W.obj i q =
      selectedImage C (X := Y) (Z := T.inducing) T.realization :=
    imageInQuotient_eq C Y (Z := T.inducing) T.realization
  have weights := weightIdentities C Y T
  have types : LowestCorrespondence C Y W (imageInQuotient C W.obj i q) :=
    hI.symm ▸ lowestCorrespondence C Y T
  have right : RealizesLowestTypes C Y W μ a T.lowestWeight T.parameter i q :=
    ⟨selectedMono C (X := Y) (Z := T.inducing) T.realization,
      selectedEpi C (X := Y) (Z := T.inducing) T.realization, weights, types⟩
  obtain ⟨N, k, p, hk, hp, he⟩ := exists_left_image C Y W δ μ a _ _ i q hs hl.1 hw right
  have htypes : LowestCorrespondence C Y W (leftImageInQuotient C W.obj k p) := he.symm ▸ types
  have hbottom := he.trans (hI.trans
    (selectedImage_eq C (X := Y) (Z := T.inducing) T.realization))
  have hu := unique_of_left_correspondence C Y δ μ a hleft W
    ⟨hW, T.lowestWeight, T.parameter, N, k, p, hk, hp, weights, htypes⟩
  refine ⟨W, hW, T.lowestWeight, T.parameter, N, k, p, hk, hp, weights, htypes,
    (hermitianCorrespondence_iff C Y T).mpr ((jointHermiticity_iff (C := C) (μ := μ) (a := a) Y T).mpr hherm),
    ?_, ?_, hu⟩
  · rw [hbottom]
    exact SignatureComparison.inclusion C Y W
      ((signatureComparison_iff C Y T _).mpr ((jointSignatures_iff (C := C) (μ := μ) (a := a) Y T).mpr hsig))
  · rw [hbottom]
    exact multiplicities_of_datum C Y δ μ a T hs hl hw ha hq hherm hsig hsel

end ClassicalFPP.ABPTV
