import ClassicalFPP.DegreeZeroLowestType
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCSelectedBottomLayerRealization
import AlgebraicFPP.HCTheorem23SelectedConstituent
import AlgebraicFPP.HCExternalBottomLayerNormalization
import AlgebraicFPP.HCRealPointHermitianPairForm
import AlgebraicFPP.HCDegreeZeroSelectedComparison
import AlgebraicFPP.HCDegreeZeroShiftedIsotypic
import AlgebraicFPP.HCDegreeZeroLeviUniqueness

noncomputable section

set_option maxHeartbeats 1000000

open CategoryTheory Langlands.RealCoveringGroups TauCeti.Comodule
open LieAlgebra ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "χ" => Q.noncompactDeterminantCharacter C.ambientPoints C.leviPoints

/-- All occurring highest weights of the Levi coefficient give shifted
ambient types in the actual selected bottom layer in degree zero.
The map into the selected constituent is independent of Hermitian
forms. -/
theorem degreeZero_occurs_and_embeds_of_shifted_highestWeight_hc
    {X : Langlands.HarishChandra.HC.{u} ρX.pair}
    (hdeg : Q.degree = 0) (Z : Representations.{u} Q.leviPair)
    (S : ABPTV.BottomLayerSubquotient Q Z X) (J : Z.V →ₗ[ℂ] X.obj.V) (hj : Function.Injective J)
    (hJ : J.rTensor B ∘ₗ (Q.normalizedLevi Z).coact =
      (restrictCompact Q.compactPairRestriction (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)).coact.comp J)
    (hbot : ∀ v, J v ∈ S.bottomLayerImage C.ambientPoints C.leviPoints)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hocc : τ.Occurs Z.coaction) :
    ∃ δ : CompactType A₀, D.IsHighestWeight δ (ξ + C.noncompactShift) ∧
      δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction ∧
      ∃ f : τ.isotypic Z.coaction →ₗ[ℂ] δ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction,
        Function.Injective f ∧ ∀ v, (f v : X.obj.V) ∈ S.bottomLayerImage C.ambientPoints C.leviPoints := by
  have htw := (Q.noncompactDeterminantTwist_highestWeight_iff C τ ξ).mpr hτ
  obtain ⟨δ, hδ⟩ := C.exists_ambientType_of_degreeZero_leviHighestWeight hdeg _ _ htw
  have hm := C.degreeZero_map_isotypic_of_shifted_highestWeight hdeg Z (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)
    J hJ δ τ ξ hδ hτ
  have hmem (v : τ.isotypic Z.coaction) : J v ∈ δ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction :=
    hm (Submodule.mem_map.mpr ⟨v, v.property, rfl⟩)
  let F : τ.isotypic Z.coaction →ₗ[ℂ] δ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction :=
    (J.comp (τ.isotypic Z.coaction).subtype).codRestrict _ hmem
  refine ⟨δ, hδ, ?_, F, fun v w h ↦ Subtype.ext (hj (congrArg Subtype.val h)), fun v ↦ hbot v⟩
  by_contra hc
  letI := τ.action
  letI := Z.coaction
  obtain ⟨f, hf⟩ := hocc
  apply hf
  apply LinearMap.ext
  intro v
  have hfv : f v ∈ τ.isotypic Z.coaction :=
    (le_iSup (fun g : Hom ℂ B (Fin τ.dim → ℂ) Z.V ↦ LinearMap.range g.toLinearMap) f) ⟨v, rfl⟩
  have hz := hmem ⟨f v, hfv⟩
  rw [δ.isotypic_eq_bot_of_absent (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction hc] at hz
  exact hj (((Submodule.mem_bot ℂ).mp hz).trans J.map_zero.symm)

/-- In degree zero the prescribed inducing type is lowest, and every
lowest type of the same Levi coefficient maps to a lowest type of the
selected constituent through the actual bottom layer. -/
theorem degreeZero_leviLowest_and_forward_hc
    {X : Langlands.HarishChandra.HC.{u} ρX.pair}
    (hdeg : Q.degree = 0) (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible)
    (S : ABPTV.BottomLayerSubquotient Q Z X) (J : Z.V →ₗ[ℂ] X.obj.V) (hj : Function.Injective J)
    (hJ : J.rTensor B ∘ₗ (Q.normalizedLevi Z).coact =
      (restrictCompact Q.compactPairRestriction (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)).coact.comp J)
    (hbot : ∀ v, J v ∈ S.bottomLayerImage C.ambientPoints C.leviPoints)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs Z.coaction) :
    C.IsLeviLowest Z τ ξ ∧
    ∀ σ η, C.IsLeviLowest Z σ η →
      ∃ δ' : CompactType A₀, D.IsHighestWeight δ' (η + C.noncompactShift) ∧
        D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ' ∧
        ∃ f : σ.isotypic Z.coaction →ₗ[ℂ] δ'.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction,
          Function.Injective f ∧ ∀ v, (f v : X.obj.V) ∈ S.bottomLayerImage C.ambientPoints C.leviPoints := by
  have hnorm (σ : LeviCompactType B) (η : C.Weight) (hs : σ.Occurs Z.coaction)
      (he : C.IsLeviHighestWeight σ η) :=
    C.shifted_cost_sub_eq_levi_cost_sub Z hZ lam hχ τ σ ξ η hτ he hocc hs
  have hmin (σ : LeviCompactType B) (η : C.Weight) (hs : σ.Occurs Z.coaction)
      (he : C.IsLeviHighestWeight σ η) : C.leviCost ξ ≤ C.leviCost η := by
    obtain ⟨δ', hδ', hd, _⟩ := C.degreeZero_occurs_and_embeds_of_shifted_highestWeight_hc
      hdeg Z S J hj hJ hbot σ η he hs
    apply sub_nonneg.mp
    rw [← hnorm σ η hs he]
    exact sub_nonneg.mpr (C.compactType_cost_le_of_isLowest hlow hδ hd hδ')
  refine ⟨⟨hocc, hτ, hmin⟩, fun σ η hs ↦ ?_⟩
  obtain ⟨hs, he, hmin'⟩ := hs
  obtain ⟨δ', hδ', hd, hf⟩ :=
    C.degreeZero_occurs_and_embeds_of_shifted_highestWeight_hc hdeg Z S J hj hJ hbot σ η he hs
  have hle : D.cost (η + C.noncompactShift) ≤ D.cost (ξ + C.noncompactShift) := by
    apply sub_nonpos.mp
    rw [hnorm σ η hs he]
    exact sub_nonpos.mpr (hmin' τ ξ hocc hτ)
  exact ⟨δ', hδ', ⟨hd, _, hδ', fun _ _ ho ht ↦
    hle.trans (C.compactType_cost_le_of_isLowest hlow hδ ho ht)⟩, hf⟩


/-- Any occurring ambient compact type contained in the lowest grading
eigenspace comes from the inducing coefficient, with the prescribed
determinant shift. -/
theorem degreeZero_inverse_of_isotypic_le_grading_hc
    {X : Langlands.HarishChandra.HC.{u} ρX.pair}
    (hdeg : Q.degree = 0) (Z : Representations.{u} Q.leviPair)
    (J : Z.V →ₗ[ℂ] X.obj.V) (hj : Function.Injective J) (s : ℂ)
    (hrange : LinearMap.range J = ((ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).action (Q.grading : 𝔤)).eigenspace s)
    (hJ : J.rTensor B ∘ₗ (Q.normalizedLevi Z).coact =
      (restrictCompact Q.compactPairRestriction (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)).coact.comp J)
    (δ : CompactType A₀) (μ : C.Weight) (hδ : D.IsHighestWeight δ μ)
    (hocc : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (hgrade : δ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction ≤ ((ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).action (Q.grading : 𝔤)).eigenspace s) :
    ∃ τ : LeviCompactType B, τ.Occurs Z.coaction ∧
      C.IsLeviHighestWeight τ (μ - C.noncompactShift) := by
  let r := Q.restriction.toCoalgHom
  have hr : Function.Injective r :=
    Q.restriction_injective_of_degree_zero C.ambientPoints C.ambientConnected hdeg
  obtain ⟨σ, _, hσ, e, he⟩ := C.exists_restrictedType_of_highestWeight hr δ μ hδ
  let D₀ := corestrictRationalComodule r δ.action
  let L := Q.normalizedLevi Z
  have he' : e.symm.toLinearMap.rTensor B ∘ₗ σ.action.coact =
      D₀.coact.comp e.symm.toLinearMap := by
    apply colinear_of_algebraicPoints C.leviPoints
    intro p z
    have h := atPoint_natural p e.toLinearMap he (e.symm z)
    change atPoint p σ.action (e (e.symm z)) = e (atPoint p D₀ (e.symm z)) at h
    rw [e.apply_symm_apply] at h
    exact (congrArg e.symm h).trans (e.symm_apply_apply _)
  letI := δ.action
  letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
  obtain ⟨f, hf⟩ := hocc
  letI := D₀
  letI := σ.action
  letI : TauCeti.Comodule ℂ B X.obj.V := corestrictRationalComodule r (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
  unfold Representations.coact at hJ
  rw [restrictCompact_coaction] at hJ
  letI := L.coaction
  let g := (corestrictHom r f).comp (⟨e.symm.toLinearMap, he'⟩ :
    Hom ℂ B (Fin σ.dim → ℂ) (Fin δ.dim → ℂ))
  have hg (x : Fin σ.dim → ℂ) : g x ∈ LinearMap.range J := by
    rw [hrange]
    apply hgrade
    exact (le_iSup (fun t : Hom ℂ A (Fin δ.dim → ℂ) X.obj.V ↦ LinearMap.range t.toLinearMap) f)
      ⟨e.symm x, rfl⟩
  let i : Hom ℂ B L.V X.obj.V := ⟨J, hJ⟩
  obtain ⟨q, hq⟩ := exists_factor_through_injective i hj g hg
  have hq₀ : q.toLinearMap ≠ 0 := by
    intro hz
    apply hf
    apply LinearMap.ext
    intro v
    have hv := LinearMap.congr_fun (congrArg Hom.toLinearMap hq) (e v)
    change J (q.toLinearMap (e v)) = f (e.symm (e v)) at hv
    rw [hz, LinearMap.zero_apply, e.symm_apply_apply] at hv
    exact hv.symm.trans J.map_zero
  let τ := characterTwistLeviType (χ)⁻¹ σ
  have hcan : characterTwistLeviType (χ) τ = σ := characterTwistLeviType_cancel (χ) σ
  have ht : (characterTwistLeviType (χ) τ).Occurs
      (letI := Z.coaction; RationalComodule.twist (V := Z.V) (χ)) := by
    rw [hcan, ← C.normalizedLevi_coaction_of_degree_zero hdeg Z]
    exact ⟨q, hq₀⟩
  refine ⟨τ, (characterTwistLeviType_occurs_iff (χ) τ Z.coaction).mp ht, ?_⟩
  apply (Q.noncompactDeterminantTwist_highestWeight_iff C τ _).mp
  rw [hcan, sub_add_cancel]
  exact hσ

/-- In compact degree zero, the inverse lowest-type comparison follows
if the ambient lowest types are contained in the least grading
eigenspace. The latter condition concerns the selected constituent. -/
theorem degreeZero_lowest_inverse_of_grading_hc
    {X : Langlands.HarishChandra.HC.{u} ρX.pair}
    (hdeg : Q.degree = 0) (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible)
    (J : Z.V →ₗ[ℂ] X.obj.V) (hj : Function.Injective J) (s : ℂ)
    (hrange : LinearMap.range J = ((ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).action (Q.grading : 𝔤)).eigenspace s)
    (hJ : J.rTensor B ∘ₗ (Q.normalizedLevi Z).coact =
      (restrictCompact Q.compactPairRestriction (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)).coact.comp J)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift)) (hmin : C.IsLeviLowest Z τ ξ)
    (hocc : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (δ' : CompactType A₀) (η : C.Weight) (hδ' : D.IsHighestWeight δ' η)
    (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ')
    (hgrade : δ'.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction ≤ ((ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).action (Q.grading : 𝔤)).eigenspace s) :
    ∃ σ ζ, C.IsLeviLowest Z σ ζ ∧ η = ζ + C.noncompactShift := by
  obtain ⟨σ, hs, hσ⟩ :=
    C.degreeZero_inverse_of_isotypic_le_grading_hc hdeg Z J hj s hrange hJ δ' η hδ' hlow.1 hgrade
  let ζ := η - C.noncompactShift
  have he : ζ + C.noncompactShift = η := sub_add_cancel _ _
  have hχ' := C.shifted_cost_sub_eq_levi_cost_sub Z hZ lam hχ τ σ ξ ζ hmin.2.1 hσ hmin.1 hs
  rw [he] at hχ'
  have hle : C.leviCost ζ ≤ C.leviCost ξ := by
    apply sub_nonpos.mp
    rw [← hχ']
    exact sub_nonpos.mpr (C.compactType_cost_le_of_isLowest hlow hδ' hocc hδ)
  exact ⟨σ, ζ, ⟨hs, hσ, fun γ ν hg hv ↦ hle.trans (hmin.2.2 γ ν hg hv)⟩, he.symm⟩




/-- Every ambient lowest type in the selected degree-zero constituent
has the least grading. Positive radical displacement would strictly
increase its Vogan cost. -/
theorem degreeZero_lowest_grading_eq_of_selected_hc
    (X : Langlands.HarishChandra.HC.{u} ρX.pair)
    (hdeg : Q.degree = 0) (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible)
    (J₀ : Z.V →ₗ[ℂ] X.obj.V) (hJ₀ : Function.Injective J₀)
    (hJ : J₀.rTensor B ∘ₗ (Q.normalizedLevi Z).coact =
      (restrictCompact Q.compactPairRestriction (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)).coact.comp J₀)
    (p : Q.oppositeInducedPair (Q.normalizedLevi Z) ⟶
      (restrictCompactFunctor Q.compactPairRestriction).obj (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X))
    (hp : Function.Surjective (linearMap p))
    (δ : CompactType A₀) (μ lambdaA : C.Weight)
    («hλ» : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA)
    (hδ : D.IsHighestWeight δ μ) (hmin : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs Z.coaction)
    (hshift : μ = ξ + C.noncompactShift)
    (hs : ∀ v, (Q.normalizedLevi Z).action Q.gradingInLevi v = μ C.compactGrading • v)
    (σ : CompactType A₀) (η : C.Weight)
    (hσ : D.IsHighestWeight σ η) (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction σ) :
    η C.compactGrading = μ C.compactGrading := by
  by_contra hne
  obtain ⟨κ, γ, roots, hγ, hroots, hη, g, hg⟩ :=
    C.exists_degreeZero_positiveRootDisplacement hdeg Z _ hs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) p hp σ η hσ hlow.1 hne
  obtain ⟨f, hf⟩ := C.exists_degreeZero_normalizedTypeHom hdeg Z δ τ ξ (hshift ▸ hδ) hτ hocc
  obtain ⟨I, J, hc, hU, _, hlevi, hcompact, _, hIJ⟩ :=
    Q.exists_degreeZero_levi_idealSplitting C.ambientPoints hdeg
  have heq := C.degreeZero_highestWeight_eq_on_radicalIdeal hdeg Z hlevi hIJ hc hcompact
    hZ δ κ μ γ hδ hγ f g hf hg
  obtain ⟨δL, hδL, hδocc⟩ := C.degreeZero_leviHighestOccurrence_of_normalizedTypeHom hdeg Z δ μ hδ f hf
  obtain ⟨κL, hκL, hκocc⟩ := C.degreeZero_leviHighestOccurrence_of_normalizedTypeHom hdeg Z κ γ hγ g hg
  have hL : (Q.normalizedLevi Z).IsIrreducible := Z.isIrreducible_twistCharacter hZ _ _ _ _ _ _
  have hreal := C.isRealWeight_sub_of_occurring_leviHighestWeights (Q.normalizedLevi Z) hL
    δL κL μ γ hδL hκL hδocc hκocc
  have hoccκ : κ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction := by
    let ρ := Q.restriction.toCoalgHom
    have hi := Q.restriction_injective_of_degree_zero C.ambientPoints C.ambientConnected hdeg
    let E := corestrictHomEquiv_of_injective ρ hi κ.action (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
    letI := corestrictRationalComodule ρ κ.action
    letI := (Q.normalizedLevi Z).coaction
    letI := κ.action
    letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
    letI : TauCeti.Comodule ℂ B X.obj.V := corestrictRationalComodule ρ (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
    unfold Representations.coact at hJ
    rw [restrictCompact_coaction] at hJ
    let G : Hom ℂ B (Q.normalizedLevi Z).V X.obj.V := ⟨J₀, hJ⟩
    let g₀ := E.symm (G.comp g)
    refine ⟨g₀, fun h ↦ hg (LinearMap.ext (fun v ↦ hJ₀ ?_))⟩
    change g₀.toLinearMap v = J₀ 0
    rw [h, LinearMap.zero_apply, map_zero]
  have hcost := C.compactType_cost_le_of_isLowest hmin hδ hoccκ hγ
  have hlt := C.degreeZero_cost_lt_of_radicalWeightDisplacement hdeg I hU μ γ η lambdaA
    «hλ» hq hcost hreal heq roots hroots hη
  exact (not_lt_of_ge (C.compactType_cost_le_of_isLowest hlow hσ hmin.1 hδ)) hlt

/-- The proper-parabolic conclusion in compact degree zero, from the prescribed Levi subquotient. -/
theorem degreeZero_conclusion_of_prescribedLeviSubquotient_hc
    (X : Langlands.HarishChandra.HC.{u} ρX.pair) (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (hdeg : Q.degree = 0)
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ) (hδ : D.IsHighestWeight δ μ)
    («hλ» : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA)
    (L : Representations.{u} Q.leviPair) (hL : L.IsIrreducible) (hHC : L.IsHarishChandra)
    (hsub : Representations.IsSubquotient L
      (Q.nilradicalCohomology C.leviPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) Q.noncompactRadicalDegree))
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter L lam)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs L.coaction)
    (hshift : μ = ξ + C.noncompactShift)
    («hλL» : C.IsLeviLambdaA ξ (lambdaA - Q.rhoU.comp C.includeCompact)) :
    ∃ Z : ABPTV.CorrespondingLeviDatum C X μ lambdaA,
      Z.HermiticityPreserved ∧ Z.HasBottomLayerSignatures ∧
      (∀ Z' : ABPTV.CorrespondingLeviDatum C X μ lambdaA, Nonempty (Z.inducing ≅ Z'.inducing)) ∧
      ∀ Y : Representations.{u} P.pairCoordinates, Y.IsIrreducible →
        Representations.IsSubquotient Y (Q.rightCohomologicalInduction Q.degree Z.inducing) →
        δ.Occurs Y.coaction → Nonempty ((ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) ≅ Y) := by
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) := Q.compactLeviTangent_finiteDimensional
  obtain ⟨⟨S₀⟩, hselect, _, hmult⟩ := C.selectedBottomLayer_exists_unique_of_prescribedLeviSubquotient_hc
    X C.leviConnected Eₐ Eₗ C.ambient_isLinearlyReductive C.levi_isLinearlyReductive
    hX δ μ lambdaA hlow hδ «hλ» hq L lam hχ hL hsub τ ξ hτ hshift hocc
  let I := Q.rightCohomologicalInduction Q.degree L
  have hδI : δ.Occurs I.coaction := by
    letI := δ.action
    letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
    letI := S₀.source.coaction
    letI := I.coaction
    obtain ⟨u, hu⟩ := hlow.1
    let i := toComoduleHom (morphism_intertwines S₀.inclusion)
    let q := toComoduleHom (morphism_intertwines S₀.quotient)
    obtain ⟨v, hv⟩ := (hmult S₀).2.surjective u
    refine ⟨i.comp v, fun hz ↦ hu ?_⟩
    have hz' : postcompose i v = postcompose i 0 := by
      rw [map_zero]
      exact Hom.ext (LinearMap.congr_fun hz)
    have hv₀ : v = 0 := (hmult S₀).1.injective hz'
    rw [hv₀, map_zero] at hv
    exact congrArg Hom.toLinearMap hv.symm
  have hδ₀ : D.IsHighestWeight δ (ξ + C.noncompactShift) := hshift ▸ hδ
  have hδ₁ := C.comparisonImage_occurs_of_highestWeight Eₐ Eₗ L lam hχ δ τ ξ hδ₀ hτ hocc hδI
  have hs := C.normalizedLevi_grading_of_occurring_highestWeight L lam hχ τ ξ hτ hocc
  obtain ⟨S, J, hSqi, hj, hrange, hJ, hbot, hS⟩ := Q.exists_degreeZeroSelectedForm_hc
    L C.ambientPoints C.leviPoints C.ambientConnected hdeg hL _ hs X hX δ hδ₁ hselect C.realAdjoint
  obtain ⟨hmin, hforw⟩ := C.degreeZero_leviLowest_and_forward_hc
    hdeg L hL S J hj hJ hbot lam hχ δ τ ξ hlow hδ₀ hτ hocc

  have hscalar := C.normalizedGradingScalar_eq_shiftedWeight_of_degree_zero hdeg ξ
  rw [← hshift] at hscalar
  obtain ⟨p, hp⟩ := Q.exists_degreeZero_selectedOppositeQuotient L C.ambientPoints C.leviPoints
    C.ambientConnected hdeg hL _ hs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) δ hδ₁ hselect
  have hs' : ∀ v, (Q.normalizedLevi L).action Q.gradingInLevi v = μ C.compactGrading • v := by
    rw [← hscalar]
    exact hs
  have hback (σ : CompactType A₀) (η : C.Weight)
      (hk : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction σ) (he : D.IsHighestWeight σ η) :
      ∃ τ' ζ, C.IsLeviLowest L τ' ζ ∧ η = ζ + C.noncompactShift := by
    have hg := (C.degreeZero_lowest_grading_eq_of_selected_hc X hdeg L hL J hj hJ p hp
      δ μ lambdaA «hλ» hq hδ hlow τ ξ hτ hocc hshift hs' σ η he hk).trans hscalar.symm
    have hiso := C.degreeZero_isotypic_le_grading_eigenspace hdeg (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) σ η he
    rw [hg] at hiso
    exact C.degreeZero_lowest_inverse_of_grading_hc hdeg L hL J hj _ hrange hJ lam hχ
      δ τ ξ hδ₀ hmin hlow.1 σ η he hk hiso
  let Z := S.toCorrespondingLeviDatum lam hHC hL hχ τ ξ hmin «hλL» hshift hforw hback
  have hreflect := C.degreeZero_inducingHermitian_of_ambientHermitian_hc X δ hX μ lambdaA ξ hlow
    hδ «hλ» hq L hL hsub τ hτ hshift hocc hdeg Eₐ Eₗ S lam hχ hHC «hλL» (hmult S).2
  have hforms (b : Z.LeviForm) (hb : b.toForm.Nondegenerate) :
      ∃ H : ABPTV.InvariantHermitianForm (P := P) ρX X, H.Nondegenerate ∧ Z.HCHasFixedFormBottomLayerSignatures H b := by
    obtain ⟨H₀, hH, hform⟩ := hS b hb
    let H := ABPTV.InvariantHermitianForm.ofPairForm X C.realAdjoint H₀
    refine ⟨H, hH, 1, one_ne_zero, fun τ' Δ hτocc hτ' _ ↦ ?_⟩
    have hshift' : (ξ + Δ) + C.noncompactShift = μ + Δ := by rw [hshift, add_right_comm]
    have hτ₀ : C.IsLeviHighestWeight τ' (ξ + Δ) := hτ'
    obtain ⟨σ, hσ, ho, _⟩ := C.degreeZero_occurs_and_embeds_of_shifted_highestWeight_hc
      hdeg L S J hj hJ hbot τ' (ξ + Δ) hτ₀ hτocc
    refine ⟨⟨σ, hshift' ▸ hσ, ho⟩, fun σ hσ ↦ ?_⟩
    exact C.degreeZero_bottomLayerFormEmbedding_of_comparison_hc hdeg L S J hj hJ hbot b H hform
      σ τ' (ξ + Δ) (hshift'.symm ▸ hσ) hτ₀
  obtain ⟨hHerm, hSign⟩ := Z.hermitian_and_signatures_of_fixed_comparisons_hc
    Eₐ.summand Eₐ.internal Eₐ.finite Eₐ.trivial Eₐ.trivial_eq hX hreflect hforms
  exact ⟨Z, hHerm, hSign, C.degreeZero_inducing_unique_of_prescribedLeviSubquotient_hc X δ hX
    μ lambdaA ξ hlow hδ «hλ» hq L hL hsub τ hτ hshift hocc hdeg Eₐ Eₗ, hselect⟩


end ClassicalFPP.BottomLayerCartan
