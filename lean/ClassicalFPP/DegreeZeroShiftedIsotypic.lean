import ClassicalFPP.ComparisonImageOccurrence
import ClassicalFPP.RealPointHermitianPairForm
import ClassicalFPP.DegreeZeroSelectedComparison
import ClassicalFPP.DeterminantIsotypicUntwist
import ClassicalFPP.NoncompactDeterminantHighestWeight
import ClassicalFPP.LeviHighestWeightComparison
import ClassicalFPP.OppositeInducedRadicalCohomology

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups TauCeti.Comodule
open LieAlgebra ClassicalFPP.GKModule ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "ρ" => Q.restriction.toCoalgHom
local notation "χ" => Q.noncompactDeterminantCharacter C.ambientPoints C.leviPoints

/-- If the compact nilradical has dimension zero, the determinant of
the full nilradical is the determinant of its noncompact part. -/
theorem determinantCharacter_eq_noncompact_of_degree_zero (hdeg : Q.degree = 0) :
    Q.determinantCharacter = (χ : B) := by
  apply C.leviPoints
  intro p
  rw [Q.noncompactDeterminantCharacter_atPoint]
  have hdim := Q.compactRadical_finrank_eq_degree.trans hdeg
  have hc := LinearMap.det_eq_one_of_finrank_eq_zero hdim
    (atPoint p (Q.compactRadicalComodule C.ambientPoints C.leviPoints))
  have hd := Q.radical_det_eq_compact_mul_noncompact C.ambientPoints C.leviPoints p
  rw [hc, one_mul] at hd
  exact (det_atPoint p Q.radicalCoaction).symm.trans hd


/-- The rational normalization in degree zero is twisting by the
noncompact determinant character. -/
theorem normalizedLevi_coaction_of_degree_zero (hdeg : Q.degree = 0)
    (Z : GKModule.{u} Q.leviPair) :
    (Q.normalizedLevi Z).coaction =
      (letI := Z.coaction; RationalComodule.twist (V := Z.V) (χ)) := by
  have he : (χ) = (⟨Q.determinantCharacter, Q.determinantCharacter_groupLike⟩ : GroupLike ℂ B) :=
    GroupLike.val_injective (C.determinantCharacter_eq_noncompact_of_degree_zero hdeg).symm
  rw [he] <;> rfl


/-- The differential of a restricted compact type is the restriction of
its original differential, on the original finite coordinate space. -/
theorem corestricted_compactType_differential (δ : CompactType A₀)
    (t : AlgebraicGroupLieAlgebra ℂ B) (v : Fin δ.dim → ℂ) :
    letI := corestrictRationalComodule (ρ) δ.action
    (P.compactTypeGKModule C.ambientPoints δ).action
        ((Q.compactLieAtLeviGroup C.ambientPoints).inclusion t) v =
      RationalComodule.lieAction (B := B) (Fin δ.dim → ℂ) t v := by
  let T := P.compactTypeGKModule C.ambientPoints δ
  change T.action ((Q.compactLieAtLeviGroup C.ambientPoints).inclusion t) v =
    LinearMap.tensorComponent (tangentFunctional B t)
      (TensorProduct.map LinearMap.id (ρ).toLinearMap (T.coact v))
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply, ← Q.compact_differential]
  exact LinearMap.congr_fun (T.differential (Q.compactInclusion t)) v

/-- Restricting an ambient compact type to the compact Levi preserves
its highest weight whenever the coordinate restriction is injective. -/
theorem exists_restrictedType_of_highestWeight
    (hρ : Function.Injective (ρ)) (δ : CompactType A₀) (μ : C.Weight)
    (hδ : D.IsHighestWeight δ μ) :
    ∃ σ : LeviCompactType B, σ.dim = δ.dim ∧ C.IsLeviHighestWeight σ μ ∧
      ∃ e : (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin σ.dim → ℂ),
        e.toLinearMap.rTensor B ∘ₗ (corestrictRationalComodule (ρ) δ.action).coact =
          σ.action.coact.comp e.toLinearMap := by
  let d := corestrictRationalComodule (ρ) δ.action
  let σ : LeviCompactType B :=
    { dim := δ.dim
      action := d
      simple := by
        let E := corestrictSubcomoduleOrderIso (ρ) hρ δ.action
        refine ⟨δ.simple.1, fun S ↦ ?_⟩
        rcases δ.simple.2 (E.symm S) with h | h
        · exact Or.inl (by simpa only [E.apply_symm_apply, E.map_bot] using congrArg E h)
        · exact Or.inr (by simpa only [E.apply_symm_apply, E.map_top] using congrArg E h) }
  let T := P.compactTypeGKModule C.ambientPoints δ
  let _ := d
  have hdiff := C.corestricted_compactType_differential δ
  have ht (t : AlgebraicGroupLieAlgebra ℂ B) :
      ((Q.compactLieAtLeviGroup C.ambientPoints).inclusion t : 𝔤) =
        Q.ambientPair.inclusion t :=
    DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion C.ambientPoints) t
  have hweightData := (P.compactTypeGKModule_highest_iff C.ambientPoints D δ μ).mp hδ
  obtain ⟨v, hv, hcart, hpos⟩ := hweightData
  refine ⟨σ, rfl, ⟨v, hv, ?_, ?_⟩, LinearEquiv.refl ℂ _, ?_⟩
  · intro H
    have hH : (Q.compactLieAtLeviGroup C.ambientPoints).inclusion (C.tangent H) = (H : P.k) :=
      Subtype.ext ((ht (C.tangent H)).trans
        ((DFunLike.congr_fun Q.levi_inclusion (C.tangent H)).symm.trans (C.tangent_eq H)))
    have hd := hdiff (C.tangent H) v
    rw [hH] at hd
    exact hd.symm.trans (hcart H)
  · intro t ht'
    obtain ⟨Y, hY, he⟩ := ht'
    have he' : (Q.compactLieAtLeviGroup C.ambientPoints).inclusion t = Y :=
      Subtype.ext ((ht t).trans he.symm)
    have hd := hdiff t v
    rw [he'] at hd
    exact hd.symm.trans (hpos ⟨Y, hY⟩)
  · change (LinearMap.id.rTensor B) ∘ₗ d.coact = d.coact.comp LinearMap.id
    rw [LinearMap.rTensor_id, LinearMap.id_comp, LinearMap.comp_id]

/-- An equivariant map from the determinant-normalized inducing
coefficient sends each full Levi isotypic space into the prescribed
shifted ambient type in compact degree zero. -/
theorem degreeZero_map_isotypic_of_shifted_highestWeight
    (hdeg : Q.degree = 0) (Z : GKModule.{u} Q.leviPair) (W : GKModule.{u} P.pairCoordinates)
    (J : Z.V →ₗ[ℂ] W.V)
    (hJ : J.rTensor B ∘ₗ (Q.normalizedLevi Z).coact =
      (restrictCompact Q.compactPairRestriction W).coact.comp J)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift)) (hτ : C.IsLeviHighestWeight τ ξ) :
    (τ.isotypic Z.coaction).map J ≤ δ.isotypic W.coaction := by
  let hρ : Function.Injective (ρ) :=
    Q.restriction_injective_of_degree_zero C.ambientPoints C.ambientConnected hdeg
  let T := corestrictRationalComodule (ρ) δ.action
  let σ := characterTwistLeviType (χ) τ
  letI := T
  letI := σ.action
  have hrestrictType := C.exists_restrictedType_of_highestWeight hρ δ _ hδ
  obtain ⟨σ₀, _, hσ₀, e₀, he₀⟩ := hrestrictType
  letI := σ₀.action
  have hσ : C.IsLeviHighestWeight σ (ξ + C.noncompactShift) :=
    (Q.noncompactDeterminantTwist_highestWeight_iff C τ ξ).mpr hτ
  have hrationalEquiv := C.exists_rationalEquiv_of_same_leviHighestWeight
    σ₀.simple σ.simple (ξ + C.noncompactShift) hσ₀ hσ
  obtain ⟨e₁, he₁⟩ := hrationalEquiv
  let E₀ : Hom ℂ B (Fin δ.dim → ℂ) (Fin σ₀.dim → ℂ) := ⟨e₀.toLinearMap, he₀⟩
  let E₁ : Hom ℂ B (Fin σ₀.dim → ℂ) (Fin σ.dim → ℂ) := ⟨e₁.toLinearMap, he₁⟩
  let E := E₁.comp E₀
  let L := Q.normalizedLevi Z
  let V := restrictCompact Q.compactPairRestriction W
  letI : TauCeti.Comodule ℂ B Z.V := L.coaction
  letI : TauCeti.Comodule ℂ B W.V := V.coaction
  let F : Hom ℂ B Z.V W.V := ⟨J, hJ⟩
  have hL := C.normalizedLevi_coaction_of_degree_zero hdeg Z
  have htwi : σ.isotypic L.coaction = τ.isotypic Z.coaction := by
    exact (congrArg σ.isotypic hL).trans (characterTwistLeviType_isotypic (χ) τ Z.coaction)
  rw [← htwi]
  apply Submodule.map_le_iff_le_comap.mpr
  apply iSup_le
  intro f
  rintro _ ⟨t, rfl⟩
  let e := e₀.trans e₁
  let g := (F.comp f).comp E
  letI := δ.action
  letI := W.coaction
  let Aδ := corestrictHomEquiv_of_injective (ρ) hρ δ.action W.coaction
  let g₀ := Aδ.symm g
  apply le_iSup (fun a : Hom ℂ A (Fin δ.dim → ℂ) W.V ↦ LinearMap.range a.toLinearMap) g₀
  refine ⟨e.symm t, ?_⟩
  change J (f (e (e.symm t))) = J (f t)
  rw [e.apply_symm_apply]



/-- Restriction of a degree-zero form comparison to any matched
isotypic spaces preserves its normalization and bottom-layer image. -/
theorem degreeZero_bottomLayerFormEmbedding_of_comparison
    {V : Type u} [AddCommGroup V] [Module ℂ V] {X : HarishChandraAction P V}
    (hdeg : Q.degree = 0) (Z : GKModule.{u} Q.leviPair)
    (S : BottomLayerSubquotient Q Z X) (J : Z.V →ₗ[ℂ] V) (hj : Function.Injective J)
    (hJ : J.rTensor B ∘ₗ (Q.normalizedLevi Z).coact =
      (restrictCompact Q.compactPairRestriction X.toGKModule).coact.comp J)
    (hbot : ∀ v, J v ∈ S.bottomLayerImage C.ambientPoints C.leviPoints)
    (b : Z.InvariantHermitianForm (Q.leviPairConjugation C.realAdjoint))
    (H : X.InvariantHermitianForm)
    (hform : ∀ v w, H.toForm (J v) (J w) = b.toForm v w)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift)) (hτ : C.IsLeviHighestWeight τ ξ) :
    ∃ e : BottomLayerFormEmbedding b.toForm H.toForm 1
        (τ.isotypic Z.coaction) (δ.isotypic X.compactAction),
      ∀ v, (e.map v : V) ∈ S.bottomLayerImage C.ambientPoints C.leviPoints := by
  have hW := C.degreeZero_map_isotypic_of_shifted_highestWeight hdeg Z X.toGKModule
    J hJ δ τ ξ hδ hτ
  let F : τ.isotypic Z.coaction →ₗ[ℂ] δ.isotypic X.compactAction :=
    (J.comp (τ.isotypic Z.coaction).subtype).codRestrict _
      (fun v ↦ hW (Submodule.mem_map.mpr ⟨v, v.property, rfl⟩))
  refine ⟨⟨F, fun v w he ↦ Subtype.ext (hj (congrArg Subtype.val he)), ?_⟩,
    fun v ↦ hbot (v : Z.V)⟩
  intro v w
  change H.toForm (J v) (J w) = (1 : ℂ) * b.toForm v w
  simpa only [one_mul] using hform (v : Z.V) (w : Z.V)


/-- In compact degree zero the same selected realization gives the
isometric bottom-layer comparisons for every pair of shifted highest
weights and every nondegenerate inducing form. -/
theorem exists_degreeZero_fixedBottomLayerComparisons
    {V : Type u} [AddCommGroup V] [Module ℂ V] (X : HarishChandraAction P V) (hX : X.IsIrreducible)
    (hdeg : Q.degree = 0) (Z : GKModule.{u} Q.leviPair) (hZ : Z.IsIrreducible)
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift)) (hτ : C.IsLeviHighestWeight τ ξ)
    (hτocc : τ.Occurs Z.coaction)
    (hδocc : δ.Occurs (Q.rightCohomologicalInduction Q.degree Z).coaction)
    (hselect : ∀ Y : GKModule.{u} P.pairCoordinates, Y.IsIrreducible →
      GKModule.IsSubquotient Y (Q.rightCohomologicalInduction Q.degree Z) →
      δ.Occurs Y.coaction → Nonempty (X.toGKModule ≅ Y)) :
    ∃ S : BottomLayerSubquotient Q Z X,
      ∀ (b : Z.InvariantHermitianForm (Q.leviPairConjugation C.realAdjoint)), b.toForm.Nondegenerate →
        ∃ H : X.InvariantHermitianForm, H.Nondegenerate ∧
          ∀ (δ' : CompactType A₀) (τ' : LeviCompactType B) (ξ' : C.Weight),
            D.IsHighestWeight δ' (ξ' + C.noncompactShift) → C.IsLeviHighestWeight τ' ξ' →
            ∃ e : BottomLayerFormEmbedding b.toForm H.toForm 1
                (τ'.isotypic Z.coaction) (δ'.isotypic X.compactAction),
              ∀ v, (e.map v : V) ∈ S.bottomLayerImage C.ambientPoints C.leviPoints := by
  have hδ' := C.comparisonImage_occurs_of_highestWeight Eₐ Eₗ Z lam hχ δ τ ξ hδ hτ hτocc hδocc
  have hs := C.normalizedLevi_grading_of_occurring_highestWeight Z lam hχ τ ξ hτ hτocc
  have hselectedForm := Q.exists_degreeZeroSelectedForm Z C.ambientPoints C.leviPoints
    C.ambientConnected hdeg hZ _ hs X hX δ hδ' hselect C.realAdjoint
  obtain ⟨S, J, _, hji, _, hJ, hbot, hS⟩ := hselectedForm
  refine ⟨S, fun b hb ↦ ?_⟩
  have hformData := hS b hb
  obtain ⟨H₀, hH, hform⟩ := hformData
  let H := HarishChandraAction.InvariantHermitianForm.ofPairForm X C.realAdjoint H₀
  exact ⟨H, hH, C.degreeZero_bottomLayerFormEmbedding_of_comparison hdeg Z S J hji hJ hbot b H hform⟩

end ClassicalFPP.BottomLayerCartan
