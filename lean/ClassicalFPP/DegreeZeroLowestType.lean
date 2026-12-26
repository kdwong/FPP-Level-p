import ClassicalFPP.DegreeZeroCompactCartanComparison
import ClassicalFPP.DegreeZeroGradingWeights
import ClassicalFPP.Theorem23SelectedConstituent
import ClassicalFPP.DegreeZeroShiftedIsotypic
import ClassicalFPP.DegreeZeroLeviUniqueness
import ClassicalFPP.LowestTypeShiftedNorm
import ClassicalFPP.CompactTypeTransport

noncomputable section

set_option maxHeartbeats 1000000

open CategoryTheory Langlands.RealCoveringGroups TauCeti.Comodule
open LieAlgebra ClassicalFPP.GKModule ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "χ" => Q.noncompactDeterminantCharacter C.ambientPoints C.leviPoints

/-- In compact degree zero every Levi highest weight is an ambient
compact highest weight. Extension is along the inverse of the
coordinate restriction. -/
theorem exists_ambientType_of_degreeZero_leviHighestWeight
    (hdeg : Q.degree = 0) (τ : LeviCompactType B) (ξ : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) :
    ∃ δ : CompactType A₀, D.IsHighestWeight δ ξ := by
  have hcoord : Function.Bijective Q.restriction :=
    ⟨Q.restriction_injective_of_degree_zero C.ambientPoints C.ambientConnected hdeg,
      Q.restriction_surjective⟩
  let e : A ≃ₐc[ℂ] B := BialgEquiv.ofBijective Q.restriction hcoord
  let c := corestrictRationalComodule e.symm.toBialgHom.toCoalgHom τ.action
  let δ : CompactType A₀ :=
    { dim := τ.dim
      action := c
      simple := by
        let O := corestrictSubcomoduleOrderIso e.symm.toBialgHom.toCoalgHom e.symm.injective τ.action
        refine ⟨τ.simple.1, fun S ↦ ?_⟩
        rcases τ.simple.2 (O.symm S) with h | h
        · exact Or.inl (by simpa only [O.apply_symm_apply, O.map_bot] using congrArg O h)
        · exact Or.inr (by simpa only [O.apply_symm_apply, O.map_top] using congrArg O h) }
  let T := P.compactTypeGKModule C.ambientPoints δ
  let c' := corestrictRationalComodule Q.restriction.toCoalgHom δ.action
  have hT' : c' = τ.action :=
    corestrictRationalComodule_equiv_cancel e.symm τ.action
  have hact (t : AlgebraicGroupLieAlgebra ℂ B) (v : Fin τ.dim → ℂ) :
      T.action ((Q.compactLieAtLeviGroup C.ambientPoints).inclusion t) v =
        (letI := τ.action; lieAction (B := B) (Fin τ.dim → ℂ) t v) := by
    have hd := C.corestricted_compactType_differential δ t v
    change T.action ((Q.compactLieAtLeviGroup C.ambientPoints).inclusion t) v =
      LinearMap.tensorComponent (tangentFunctional B t) (c'.coact v) at hd
    rw [hT'] at hd
    exact hd
  have hi (t : AlgebraicGroupLieAlgebra ℂ B) :
      ((Q.compactLieAtLeviGroup C.ambientPoints).inclusion t : 𝔤) =
        Q.ambientPair.inclusion t :=
    DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion C.ambientPoints) t
  have hsurj := Q.compactLieAtLeviGroup_full_of_restriction_bijective C.ambientPoints hcoord
  obtain ⟨v, hv, hcart, hpos⟩ := hτ
  refine ⟨δ, (P.compactTypeGKModule_highest_iff C.ambientPoints D δ ξ).mpr ⟨v, hv, ?_, ?_⟩⟩
  · intro H
    have hH : (Q.compactLieAtLeviGroup C.ambientPoints).inclusion (C.tangent H) = (H : P.k) :=
      Subtype.ext ((hi (C.tangent H)).trans
        ((DFunLike.congr_fun Q.levi_inclusion (C.tangent H)).symm.trans (C.tangent_eq H)))
    rw [← hH, hact]
    exact hcart H
  · intro Y
    obtain ⟨t, ht⟩ := hsurj (Y : P.k)
    have hm : Q.ambientPair.inclusion t ∈
        (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl :=
      ⟨Y, Y.property, (congrArg Subtype.val ht).symm.trans (hi t)⟩
    rw [← ht, hact]
    exact hpos t hm

/-- All occurring highest weights of the Levi coefficient give shifted
ambient types in the actual selected bottom layer in degree zero.
The map into the selected constituent is independent of Hermitian
forms. -/
theorem degreeZero_occurs_and_embeds_of_shifted_highestWeight
    {V : Type u} [AddCommGroup V] [Module ℂ V] {X : HarishChandraAction P V}
    (hdeg : Q.degree = 0) (Z : GKModule.{u} Q.leviPair)
    (S : BottomLayerSubquotient Q Z X) (J : Z.V →ₗ[ℂ] V) (hj : Function.Injective J)
    (hJ : J.rTensor B ∘ₗ (Q.normalizedLevi Z).coact =
      (restrictCompact Q.compactPairRestriction X.toGKModule).coact.comp J)
    (hbot : ∀ v, J v ∈ S.bottomLayerImage C.ambientPoints C.leviPoints)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hocc : τ.Occurs Z.coaction) :
    ∃ δ : CompactType A₀, D.IsHighestWeight δ (ξ + C.noncompactShift) ∧
      δ.Occurs X.compactAction ∧
      ∃ f : τ.isotypic Z.coaction →ₗ[ℂ] δ.isotypic X.compactAction,
        Function.Injective f ∧ ∀ v, (f v : V) ∈ S.bottomLayerImage C.ambientPoints C.leviPoints := by
  have htw := (Q.noncompactDeterminantTwist_highestWeight_iff C τ ξ).mpr hτ
  obtain ⟨δ, hδ⟩ := C.exists_ambientType_of_degreeZero_leviHighestWeight hdeg _ _ htw
  have hm := C.degreeZero_map_isotypic_of_shifted_highestWeight hdeg Z X.toGKModule
    J hJ δ τ ξ hδ hτ
  have hmem (v : τ.isotypic Z.coaction) : J v ∈ δ.isotypic X.compactAction :=
    hm (Submodule.mem_map.mpr ⟨v, v.property, rfl⟩)
  let F : τ.isotypic Z.coaction →ₗ[ℂ] δ.isotypic X.compactAction :=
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
  rw [δ.isotypic_eq_bot_of_absent X.compactAction hc] at hz
  exact hj (((Submodule.mem_bot ℂ).mp hz).trans J.map_zero.symm)

/-- In degree zero the prescribed inducing type is lowest, and every
lowest type of the same Levi coefficient maps to a lowest type of the
selected constituent through the actual bottom layer. -/
theorem degreeZero_leviLowest_and_forward
    {V : Type u} [AddCommGroup V] [Module ℂ V] {X : HarishChandraAction P V}
    (hdeg : Q.degree = 0) (Z : GKModule.{u} Q.leviPair) (hZ : Z.IsIrreducible)
    (S : BottomLayerSubquotient Q Z X) (J : Z.V →ₗ[ℂ] V) (hj : Function.Injective J)
    (hJ : J.rTensor B ∘ₗ (Q.normalizedLevi Z).coact =
      (restrictCompact Q.compactPairRestriction X.toGKModule).coact.comp J)
    (hbot : ∀ v, J v ∈ S.bottomLayerImage C.ambientPoints C.leviPoints)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hlow : D.IsLowest X.compactAction δ)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs Z.coaction) :
    C.IsLeviLowest Z τ ξ ∧
    ∀ σ η, C.IsLeviLowest Z σ η →
      ∃ δ' : CompactType A₀, D.IsHighestWeight δ' (η + C.noncompactShift) ∧
        D.IsLowest X.compactAction δ' ∧
        ∃ f : σ.isotypic Z.coaction →ₗ[ℂ] δ'.isotypic X.compactAction,
          Function.Injective f ∧ ∀ v, (f v : V) ∈ S.bottomLayerImage C.ambientPoints C.leviPoints := by
  have hnorm (σ : LeviCompactType B) (η : C.Weight) (hs : σ.Occurs Z.coaction)
      (he : C.IsLeviHighestWeight σ η) :=
    C.shifted_cost_sub_eq_levi_cost_sub Z hZ lam hχ τ σ ξ η hτ he hocc hs
  have hmin (σ : LeviCompactType B) (η : C.Weight) (hs : σ.Occurs Z.coaction)
      (he : C.IsLeviHighestWeight σ η) : C.leviCost ξ ≤ C.leviCost η := by
    obtain ⟨δ', hδ', hd, _⟩ := C.degreeZero_occurs_and_embeds_of_shifted_highestWeight
      hdeg Z S J hj hJ hbot σ η he hs
    apply sub_nonneg.mp
    rw [← hnorm σ η hs he]
    exact sub_nonneg.mpr (C.compactType_cost_le_of_isLowest hlow hδ hd hδ')
  refine ⟨⟨hocc, hτ, hmin⟩, fun σ η hs ↦ ?_⟩
  obtain ⟨hs, he, hmin'⟩ := hs
  obtain ⟨δ', hδ', hd, hf⟩ :=
    C.degreeZero_occurs_and_embeds_of_shifted_highestWeight hdeg Z S J hj hJ hbot σ η he hs
  have hle : D.cost (η + C.noncompactShift) ≤ D.cost (ξ + C.noncompactShift) := by
    apply sub_nonpos.mp
    rw [hnorm σ η hs he]
    exact sub_nonpos.mpr (hmin' τ ξ hocc hτ)
  exact ⟨δ', hδ', ⟨hd, _, hδ', fun _ _ ho ht ↦
    hle.trans (C.compactType_cost_le_of_isLowest hlow hδ ho ht)⟩, hf⟩


/-- Any occurring ambient compact type contained in the lowest grading
eigenspace comes from the inducing coefficient, with the prescribed
determinant shift. -/
theorem degreeZero_inverse_of_isotypic_le_grading
    {V : Type u} [AddCommGroup V] [Module ℂ V] {X : HarishChandraAction P V}
    (hdeg : Q.degree = 0) (Z : GKModule.{u} Q.leviPair)
    (J : Z.V →ₗ[ℂ] V) (hj : Function.Injective J) (s : ℂ)
    (hrange : LinearMap.range J = (X.toGKModule.action (Q.grading : 𝔤)).eigenspace s)
    (hJ : J.rTensor B ∘ₗ (Q.normalizedLevi Z).coact =
      (restrictCompact Q.compactPairRestriction X.toGKModule).coact.comp J)
    (δ : CompactType A₀) (μ : C.Weight) (hδ : D.IsHighestWeight δ μ)
    (hocc : δ.Occurs X.compactAction)
    (hgrade : δ.isotypic X.compactAction ≤ (X.toGKModule.action (Q.grading : 𝔤)).eigenspace s) :
    ∃ τ : LeviCompactType B, τ.Occurs Z.coaction ∧
      C.IsLeviHighestWeight τ (μ - C.noncompactShift) := by
  let r := Q.restriction.toCoalgHom
  have hr : Function.Injective r :=
    Q.restriction_injective_of_degree_zero C.ambientPoints C.ambientConnected hdeg
  obtain ⟨σ, _, hσ, e, he⟩ := C.exists_restrictedType_of_highestWeight hr δ μ hδ
  let D₀ := corestrictRationalComodule r δ.action
  let M := restrictCompact Q.compactPairRestriction X.toGKModule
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
  letI := X.compactAction
  obtain ⟨f, hf⟩ := hocc
  letI := D₀
  letI := σ.action
  letI : TauCeti.Comodule ℂ B V := M.coaction
  letI := L.coaction
  let g := (corestrictHom r f).comp (⟨e.symm.toLinearMap, he'⟩ :
    Hom ℂ B (Fin σ.dim → ℂ) (Fin δ.dim → ℂ))
  have hg (x : Fin σ.dim → ℂ) : g x ∈ LinearMap.range J := by
    rw [hrange]
    apply hgrade
    exact (le_iSup (fun t : Hom ℂ A (Fin δ.dim → ℂ) V ↦ LinearMap.range t.toLinearMap) f)
      ⟨e.symm x, rfl⟩
  let i : Hom ℂ B L.V V := ⟨J, hJ⟩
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
theorem degreeZero_lowest_inverse_of_grading
    {V : Type u} [AddCommGroup V] [Module ℂ V] {X : HarishChandraAction P V}
    (hdeg : Q.degree = 0) (Z : GKModule.{u} Q.leviPair) (hZ : Z.IsIrreducible)
    (J : Z.V →ₗ[ℂ] V) (hj : Function.Injective J) (s : ℂ)
    (hrange : LinearMap.range J = (X.toGKModule.action (Q.grading : 𝔤)).eigenspace s)
    (hJ : J.rTensor B ∘ₗ (Q.normalizedLevi Z).coact =
      (restrictCompact Q.compactPairRestriction X.toGKModule).coact.comp J)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift)) (hmin : C.IsLeviLowest Z τ ξ)
    (hocc : δ.Occurs X.compactAction)
    (δ' : CompactType A₀) (η : C.Weight) (hδ' : D.IsHighestWeight δ' η)
    (hlow : D.IsLowest X.compactAction δ')
    (hgrade : δ'.isotypic X.compactAction ≤ (X.toGKModule.action (Q.grading : 𝔤)).eigenspace s) :
    ∃ σ ζ, C.IsLeviLowest Z σ ζ ∧ η = ζ + C.noncompactShift := by
  obtain ⟨σ, hs, hσ⟩ :=
    C.degreeZero_inverse_of_isotypic_le_grading hdeg Z J hj s hrange hJ δ' η hδ' hlow.1 hgrade
  let ζ := η - C.noncompactShift
  have he : ζ + C.noncompactShift = η := sub_add_cancel _ _
  have hχ' := C.shifted_cost_sub_eq_levi_cost_sub Z hZ lam hχ τ σ ξ ζ hmin.2.1 hσ hmin.1 hs
  rw [he] at hχ'
  have hle : C.leviCost ζ ≤ C.leviCost ξ := by
    apply sub_nonpos.mp
    rw [← hχ']
    exact sub_nonpos.mpr (C.compactType_cost_le_of_isLowest hlow hδ' hocc hδ)
  exact ⟨σ, ζ, ⟨hs, hσ, fun γ ν hg hv ↦ hle.trans (hmin.2.2 γ ν hg hv)⟩, he.symm⟩




private theorem exists_degreeZero_normalizedTypeHom
    (hdeg : Q.degree = 0) (Z : GKModule.{u} Q.leviPair)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs Z.coaction) :
    letI := corestrictRationalComodule Q.restriction.toCoalgHom δ.action
    letI := (Q.normalizedLevi Z).coaction
    ∃ f : Hom ℂ B (Fin δ.dim → ℂ) (Q.normalizedLevi Z).V, f.toLinearMap ≠ 0 := by
  let ρ := Q.restriction.toCoalgHom
  have hρ := Q.restriction_injective_of_degree_zero C.ambientPoints C.ambientConnected hdeg
  obtain ⟨σ, _, hσ, e₀, he₀⟩ := C.exists_restrictedType_of_highestWeight hρ δ _ hδ
  let τ' := characterTwistLeviType (χ) τ
  have hτ' : C.IsLeviHighestWeight τ' (ξ + C.noncompactShift) :=
    (Q.noncompactDeterminantTwist_highestWeight_iff C τ ξ).mpr hτ
  letI := σ.action
  letI := τ'.action
  obtain ⟨e₁, he₁⟩ := C.exists_rationalEquiv_of_same_leviHighestWeight σ.simple τ'.simple _ hσ hτ'
  have hf : τ'.Occurs (Q.normalizedLevi Z).coaction := by
    rw [C.normalizedLevi_coaction_of_degree_zero hdeg Z]
    exact (characterTwistLeviType_occurs_iff (χ) τ Z.coaction).mpr hocc
  letI := corestrictRationalComodule ρ δ.action
  letI := (Q.normalizedLevi Z).coaction
  obtain ⟨f, hf⟩ := hf
  let E₀ : Hom ℂ B (Fin δ.dim → ℂ) (Fin σ.dim → ℂ) := ⟨e₀.toLinearMap, he₀⟩
  let E₁ : Hom ℂ B (Fin σ.dim → ℂ) (Fin τ'.dim → ℂ) := ⟨e₁.toLinearMap, he₁⟩
  refine ⟨f.comp (E₁.comp E₀), fun hz ↦ hf (LinearMap.ext (fun w ↦ ?_))⟩
  obtain ⟨v, rfl⟩ := (e₁.surjective.comp e₀.surjective) w
  exact LinearMap.congr_fun hz v

private theorem degreeZero_leviHighestOccurrence_of_normalizedTypeHom
    (hdeg : Q.degree = 0) (Z : GKModule.{u} Q.leviPair)
    (κ : CompactType A₀) (γ : C.Weight) (hγ : D.IsHighestWeight κ γ)
    (f : letI := corestrictRationalComodule Q.restriction.toCoalgHom κ.action
      letI := (Q.normalizedLevi Z).coaction
      Hom ℂ B (Fin κ.dim → ℂ) (Q.normalizedLevi Z).V)
    (hf : letI := corestrictRationalComodule Q.restriction.toCoalgHom κ.action
      letI := (Q.normalizedLevi Z).coaction
      f.toLinearMap ≠ 0) :
    ∃ σ : LeviCompactType B, C.IsLeviHighestWeight σ γ ∧
      σ.Occurs (Q.normalizedLevi Z).coaction := by
  let ρ := Q.restriction.toCoalgHom
  have hρ := Q.restriction_injective_of_degree_zero C.ambientPoints C.ambientConnected hdeg
  obtain ⟨σ, _, hσ, e, he⟩ := C.exists_restrictedType_of_highestWeight hρ κ γ hγ
  letI := corestrictRationalComodule ρ κ.action
  letI := σ.action
  letI := (Q.normalizedLevi Z).coaction
  let E : Hom ℂ B (Fin σ.dim → ℂ) (Fin κ.dim → ℂ) :=
    ⟨e.symm.toLinearMap, by
      apply LinearMap.ext
      intro w
      obtain ⟨v, rfl⟩ := e.surjective w
      change e.symm.toLinearMap.rTensor B (σ.action.coact (e v)) =
        (corestrictRationalComodule ρ κ.action).coact (e.symm (e v))
      rw [← show e.toLinearMap.rTensor B ((corestrictRationalComodule ρ κ.action).coact v) =
        σ.action.coact (e v) from LinearMap.congr_fun he v, ← LinearMap.comp_apply,
        ← LinearMap.rTensor_comp, LinearEquiv.symm_comp, LinearMap.rTensor_id,
        LinearMap.id_apply, e.symm_apply_apply]⟩
  refine ⟨σ, hσ, f.comp E, fun h ↦ hf (LinearMap.ext (fun v ↦ ?_))⟩
  have hv := LinearMap.congr_fun h (e v)
  change f (e.symm (e v)) = 0 at hv
  rwa [e.symm_apply_apply] at hv

/-- Every ambient lowest type in the selected degree-zero constituent
has the least grading. Positive radical displacement would strictly
increase its Vogan cost. -/
theorem degreeZero_lowest_grading_eq_of_selected
    {V : Type u} [AddCommGroup V] [Module ℂ V] (X : HarishChandraAction P V)
    (hdeg : Q.degree = 0) (Z : GKModule.{u} Q.leviPair) (hZ : Z.IsIrreducible)
    (J₀ : Z.V →ₗ[ℂ] V) (hJ₀ : Function.Injective J₀)
    (hJ : J₀.rTensor B ∘ₗ (Q.normalizedLevi Z).coact =
      (restrictCompact Q.compactPairRestriction X.toGKModule).coact.comp J₀)
    (p : Q.oppositeInducedPair (Q.normalizedLevi Z) ⟶
      (restrictCompactFunctor Q.compactPairRestriction).obj X.toGKModule)
    (hp : Function.Surjective (linearMap p))
    (δ : CompactType A₀) (μ lambdaA : C.Weight)
    («hλ» : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA)
    (hδ : D.IsHighestWeight δ μ) (hmin : D.IsLowest X.compactAction δ)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs Z.coaction)
    (hshift : μ = ξ + C.noncompactShift)
    (hs : ∀ v, (Q.normalizedLevi Z).action Q.gradingInLevi v = μ C.compactGrading • v)
    (σ : CompactType A₀) (η : C.Weight)
    (hσ : D.IsHighestWeight σ η) (hlow : D.IsLowest X.compactAction σ) :
    η C.compactGrading = μ C.compactGrading := by
  by_contra hne
  obtain ⟨κ, γ, roots, hγ, hroots, hη, g, hg⟩ :=
    C.exists_degreeZero_positiveRootDisplacement hdeg Z _ hs X.toGKModule p hp σ η hσ hlow.1 hne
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
  have hoccκ : κ.Occurs X.compactAction := by
    let ρ := Q.restriction.toCoalgHom
    have hi := Q.restriction_injective_of_degree_zero C.ambientPoints C.ambientConnected hdeg
    let E := corestrictHomEquiv_of_injective ρ hi κ.action X.compactAction
    letI := corestrictRationalComodule ρ κ.action
    letI := (Q.normalizedLevi Z).coaction
    letI := κ.action
    letI := X.compactAction
    letI : TauCeti.Comodule ℂ B V := (restrictCompact Q.compactPairRestriction X.toGKModule).coaction
    let G : Hom ℂ B (Q.normalizedLevi Z).V V := ⟨J₀, hJ⟩
    let g₀ := E.symm (G.comp g)
    refine ⟨g₀, fun h ↦ hg (LinearMap.ext (fun v ↦ hJ₀ ?_))⟩
    change g₀.toLinearMap v = J₀ 0
    rw [h, LinearMap.zero_apply, map_zero]
  have hcost := C.compactType_cost_le_of_isLowest hmin hδ hoccκ hγ
  have hlt := C.degreeZero_cost_lt_of_radicalWeightDisplacement hdeg I hU μ γ η lambdaA
    «hλ» hq hcost hreal heq roots hroots hη
  exact (not_lt_of_ge (C.compactType_cost_le_of_isLowest hlow hσ hmin.1 hδ)) hlt

/-- The proper-parabolic conclusion in compact degree zero, from the prescribed Levi subquotient. -/
theorem degreeZero_conclusion_of_prescribedLeviSubquotient
    {V : Type u} [AddCommGroup V] [Module ℂ V] (X : HarishChandraAction P V) (hX : X.IsIrreducible)
    (hdeg : Q.degree = 0)
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hlow : D.IsLowest X.compactAction δ) (hδ : D.IsHighestWeight δ μ)
    («hλ» : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA)
    (L : GKModule.{u} Q.leviPair) (hL : L.IsIrreducible) (hHC : L.IsHarishChandra)
    (hsub : GKModule.IsSubquotient L
      (Q.nilradicalCohomology C.leviPoints X.toGKModule Q.noncompactRadicalDegree))
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter L lam)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs L.coaction)
    (hshift : μ = ξ + C.noncompactShift)
    («hλL» : C.IsLeviLambdaA ξ (lambdaA - Q.rhoU.comp C.includeCompact)) :
    ∃ Z : CorrespondingLeviDatum C X μ lambdaA,
      Z.HermiticityPreserved ∧ Z.HasBottomLayerSignatures ∧
      (∀ Z' : CorrespondingLeviDatum C X μ lambdaA, Nonempty (Z.inducing ≅ Z'.inducing)) ∧
      ∀ Y : GKModule.{u} P.pairCoordinates, Y.IsIrreducible →
        GKModule.IsSubquotient Y (Q.rightCohomologicalInduction Q.degree Z.inducing) →
        δ.Occurs Y.coaction → Nonempty (X.toGKModule ≅ Y) := by
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) := Q.compactLeviTangent_finiteDimensional
  obtain ⟨⟨S₀⟩, hselect, _, hmult⟩ := C.selectedBottomLayer_exists_unique_of_prescribedLeviSubquotient
    X C.leviConnected Eₐ Eₗ C.ambient_isLinearlyReductive C.levi_isLinearlyReductive
    hX δ μ lambdaA hlow hδ «hλ» hq L lam hχ hL hsub τ ξ hτ hshift hocc
  let I := Q.rightCohomologicalInduction Q.degree L
  have hδI : δ.Occurs I.coaction := by
    letI := δ.action
    letI := X.compactAction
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
  obtain ⟨S, J, hSqi, hj, hrange, hJ, hbot, hS⟩ := Q.exists_degreeZeroSelectedForm
    L C.ambientPoints C.leviPoints C.ambientConnected hdeg hL _ hs X hX δ hδ₁ hselect C.realAdjoint
  obtain ⟨hmin, hforw⟩ := C.degreeZero_leviLowest_and_forward
    hdeg L hL S J hj hJ hbot lam hχ δ τ ξ hlow hδ₀ hτ hocc

  have hscalar := C.normalizedGradingScalar_eq_shiftedWeight_of_degree_zero hdeg ξ
  rw [← hshift] at hscalar
  obtain ⟨p, hp⟩ := Q.exists_degreeZero_selectedOppositeQuotient L C.ambientPoints C.leviPoints
    C.ambientConnected hdeg hL _ hs X.toGKModule δ hδ₁ hselect
  have hs' : ∀ v, (Q.normalizedLevi L).action Q.gradingInLevi v = μ C.compactGrading • v := by
    rw [← hscalar]
    exact hs
  have hback (σ : CompactType A₀) (η : C.Weight)
      (hk : D.IsLowest X.compactAction σ) (he : D.IsHighestWeight σ η) :
      ∃ τ' ζ, C.IsLeviLowest L τ' ζ ∧ η = ζ + C.noncompactShift := by
    have hg := (C.degreeZero_lowest_grading_eq_of_selected X hdeg L hL J hj hJ p hp
      δ μ lambdaA «hλ» hq hδ hlow τ ξ hτ hocc hshift hs' σ η he hk).trans hscalar.symm
    have hiso := C.degreeZero_isotypic_le_grading_eigenspace hdeg X.toGKModule σ η he
    rw [hg] at hiso
    exact C.degreeZero_lowest_inverse_of_grading hdeg L hL J hj _ hrange hJ lam hχ
      δ τ ξ hδ₀ hmin hlow.1 σ η he hk hiso
  let Z := S.toCorrespondingLeviDatum lam hHC hL hχ τ ξ hmin «hλL» hshift hforw hback
  have hreflect := C.degreeZero_inducingHermitian_of_ambientHermitian X δ hX μ lambdaA ξ hlow
    hδ «hλ» hq L hL hsub τ hτ hshift hocc hdeg Eₐ Eₗ S lam hχ hHC «hλL» (hmult S).2
  have hforms (b : Z.LeviForm) (hb : b.toForm.Nondegenerate) :
      ∃ H : X.InvariantHermitianForm, H.Nondegenerate ∧ Z.HasFixedFormBottomLayerSignatures H b := by
    obtain ⟨H₀, hH, hform⟩ := hS b hb
    let H := HarishChandraAction.InvariantHermitianForm.ofPairForm X C.realAdjoint H₀
    refine ⟨H, hH, 1, one_ne_zero, fun τ' Δ hτocc hτ' _ ↦ ?_⟩
    have hshift' : (ξ + Δ) + C.noncompactShift = μ + Δ := by rw [hshift, add_right_comm]
    have hτ₀ : C.IsLeviHighestWeight τ' (ξ + Δ) := hτ'
    obtain ⟨σ, hσ, ho, _⟩ := C.degreeZero_occurs_and_embeds_of_shifted_highestWeight
      hdeg L S J hj hJ hbot τ' (ξ + Δ) hτ₀ hτocc
    refine ⟨⟨σ, hshift' ▸ hσ, ho⟩, fun σ hσ ↦ ?_⟩
    exact C.degreeZero_bottomLayerFormEmbedding_of_comparison hdeg L S J hj hJ hbot b H hform
      σ τ' (ξ + Δ) (hshift'.symm ▸ hσ) hτ₀
  obtain ⟨hHerm, hSign⟩ := Z.hermitian_and_signatures_of_fixed_comparisons
    Eₐ.summand Eₐ.internal Eₐ.finite Eₐ.trivial Eₐ.trivial_eq hX hreflect hforms
  exact ⟨Z, hHerm, hSign, C.degreeZero_inducing_unique_of_prescribedLeviSubquotient X δ hX
    μ lambdaA ξ hlow hδ «hλ» hq L hL hsub τ hτ hshift hocc hdeg Eₐ Eₗ, hselect⟩


end ClassicalFPP.BottomLayerCartan
