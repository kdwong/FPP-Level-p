import SharedGK.Modules.Basic
import ClassicalFPP.HomAlongCoaction
import ClassicalFPP.TensorHighestWeightBasisExtraction
import ClassicalFPP.DegreeZeroGradingWeights
import ClassicalFPP.DegreeZeroFixedProjection
import ClassicalFPP.RationalOppositeInducedLeviPieces
import ClassicalFPP.RationalSemisimple
import ClassicalFPP.RationalIsotypicExhaustion
import ClassicalFPP.CompactTypeTransport

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct MonoidAlgebra

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (Z : Representations.{u} Q.leviPair)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "R" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap
local notation "Res" => restrictCompactFunctor Q.compactPairRestriction

/-- In degree zero the selected constituent containing the prescribed
type receives the ordinary comparison quotient. -/
theorem exists_degreeZero_selectedOppositeQuotient
    (hC : AlgebraicPointsSeparate A) (hB : AlgebraicPointsSeparate B)
    (hc : ∀ e : A, e * e = e → e = 0 ∨ e = 1) (hdeg : Q.degree = 0)
    (hZ : Z.IsIrreducible) (s : ℂ) (hs : ∀ v, (Q.normalizedLevi Z).action Q.gradingInLevi v = s • v)
    (X : Representations.{u} P.pairCoordinates) (δ : CompactType A₀)
    (hocc : δ.Occurs (intertwinerImage ((R Q.degree).map (Q.normalizedOppositeToCoinduced Z))).coaction)
    (hselect : ∀ Y : Representations.{u} P.pairCoordinates, Y.IsIrreducible →
      Representations.IsSubquotient Y (Q.rightCohomologicalInduction Q.degree Z) →
      δ.Occurs Y.coaction → Nonempty (X ≅ Y)) :
    ∃ p : Q.oppositeInducedPair (Q.normalizedLevi Z) ⟶ (Res).obj X,
      Function.Surjective (linearMap p) := by
  let a := Q.normalizedOppositeToCoinduced Z
  let f := (R Q.degree).map a
  let Y := intertwinerImage f
  let i : Y ⟶ Q.rightCohomologicalInduction Q.degree Z :=
    ofMap (linearImage f).inclusion (linearImage f).inclusion_intertwines
  have hY : Y.IsIrreducible := by
    exact (congrArg (fun d : ℕ ↦ (intertwinerImage ((R d).map a)).IsIrreducible) hdeg).mpr
      (Q.degreeZeroComparisonImage_isIrreducible hC hc hdeg Z hZ s hs)
  obtain ⟨e⟩ := hselect Y hY ⟨Y, i, 𝟙 Y, Subtype.val_injective, fun _ ↦ ⟨_, rfl⟩⟩ hocc
  obtain ⟨e₀, _, _⟩ := Q.exists_degreeZeroComparisonImageEmbedding Z hC hB hc hdeg s hs
  refine ⟨intertwinerToImage a ≫ e₀.inv ≫ (Res).map e.inv, ?_⟩
  exact (surjective_of_epi e.inv).comp ((surjective_of_epi e₀.inv).comp
    (intertwinerToImage_surjective a))

end ClassicalFPP.ProperThetaStableParabolic

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "ρ" => Q.restriction.toCoalgHom
local notation "R" => restrictCompactFunctor Q.compactPairRestriction

include C in
private theorem simple_corestrict_of_degree_zero (hdeg : Q.degree = 0) (δ : CompactType A₀) :
    letI := corestrictRationalComodule (ρ) δ.action
    ∀ S : TauCeti.Subcomodule ℂ B (Fin δ.dim → ℂ), S = ⊥ ∨ S = ⊤ := by
  let E := corestrictSubcomoduleOrderIso (ρ)
    (Q.restriction_injective_of_degree_zero C.ambientPoints C.ambientConnected hdeg) δ.action
  refine fun S ↦ ?_
  rcases δ.simple.2 (E.symm S) with h | h
  · exact Or.inl (by simpa only [E.apply_symm_apply, E.map_bot] using congrArg E h)
  · exact Or.inr (by simpa only [E.apply_symm_apply, E.map_top] using congrArg E h)

include C in
private theorem exists_rational_retraction
    {V : Type u} {W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (c : TauCeti.Comodule ℂ B W) (d : TauCeti.Comodule ℂ B V)
    (f : letI := c; letI := d; Hom ℂ B W V) (hf : Function.Injective f) :
    letI := c
    letI := d
    ∃ r : Hom ℂ B V W, ∀ w, r (f w) = w := by
  letI := c
  letI := d
  let K := WithConv (B →ₐ[ℂ] ℂ)
  let π := pointRepresentation c
  let σ := pointRepresentation d
  let F := Representation.IntertwiningMap.equivLinearMapAsModule π σ (pointHomEquiv C.leviPoints c d f)
  letI : IsSemisimpleModule ℂ[K] σ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp
      (pointRepresentation_semisimple C.leviPoints C.levi_isLinearlyReductive d)
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property F
    (show Function.Injective F from hf) (LinearMap.id («R» := ℂ[K]) (M := π.asModule))
  exact ⟨(pointHomEquiv C.leviPoints d c).symm
    ((Representation.IntertwiningMap.equivLinearMapAsModule σ π).symm r),
    fun x ↦ LinearMap.congr_fun hr x⟩

set_option maxHeartbeats 800000 in
include C in
/-- A nonzero linear map from a tensor with a degree-zero Levi
coefficient is nonzero on the image of some simple compact type of
that coefficient. -/
private theorem exists_nonzero_restriction_to_compactType
    (hdeg : Q.degree = 0)
    {E L : Type u} {W : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup L] [Module ℂ L]
    [AddCommGroup W] [Module ℂ W] (cL : TauCeti.Comodule ℂ B L)
    (F : E ⊗[ℂ] L →ₗ[ℂ] W) (hF : F ≠ 0) :
    ∃ κ : CompactType A₀,
      letI := corestrictRationalComodule (ρ) κ.action
      letI := cL
      ∃ f : Hom ℂ B (Fin κ.dim → ℂ) L,
        F.comp (TensorProduct.map LinearMap.id f.toLinearMap) ≠ 0 := by
  let e : A ≃ₐc[ℂ] B := BialgEquiv.ofBijective Q.restriction
    ⟨Q.restriction_injective_of_degree_zero C.ambientPoints C.ambientConnected hdeg,
      Q.restriction_surjective⟩
  let c := corestrictRationalComodule e.symm.toBialgHom.toCoalgHom cL
  have hc : corestrictRationalComodule (ρ) c = cL :=
    corestrictRationalComodule_equiv_cancel e.symm cL
  classical
  by_contra h
  apply hF
  apply TensorProduct.ext'
  intro v w
  let G := F.comp (TensorProduct.mk ℂ E L v)
  have hG (κ : CompactType A₀) : κ.isotypic c ≤ G.ker := by
    letI := κ.action
    letI := c
    letI := corestrictRationalComodule (ρ) κ.action
    letI := cL
    apply iSup_le
    intro j
    have hj := (corestrict_colinear_iff (ρ) e.injective κ.action c j.toLinearMap).mpr j.map_coact
    rw [hc] at hj
    let j' : Hom ℂ B (Fin κ.dim → ℂ) L := ⟨j.toLinearMap, hj⟩
    rintro _ ⟨x, rfl⟩
    have hz : F.comp (TensorProduct.map LinearMap.id j'.toLinearMap) = 0 := by
      by_contra hj
      exact h ⟨κ, j', hj⟩
    exact LinearMap.congr_fun hz (v ⊗ₜ[ℂ] x)
  have htop := CompactType.iSup_isotypic_eq_top c C.ambient_isLinearlyReductive
  have hw : w ∈ ⨆ κ : CompactType A₀, κ.isotypic c := by
    rw [htop]
    exact Submodule.mem_top
  exact (iSup_le hG) hw

include C in
private theorem compact_tensor_section_of_degree_zero
    (hdeg : Q.degree = 0) (δ : CompactType A₀)
    {E L : Type u} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup L] [Module ℂ L]
    (cE : TauCeti.Comodule ℂ B E) (cL : TauCeti.Comodule ℂ B L) :
    letI := cE
    letI := cL
    letI := tensor ℂ B E L
    letI := corestrictRationalComodule (ρ) δ.action
    ∀ (F : Hom ℂ B (E ⊗[ℂ] L) (Fin δ.dim → ℂ)), F.toLinearMap ≠ 0 →
    ∃ κ : CompactType A₀,
      letI := corestrictRationalComodule (ρ) δ.action
      letI := corestrictRationalComodule (ρ) κ.action
      letI := cL
      letI := cE
      letI := tensor ℂ B E (Fin κ.dim → ℂ)
      (∃ f : Hom ℂ B (Fin κ.dim → ℂ) L, f.toLinearMap ≠ 0) ∧
        ∃ i : Hom ℂ B (Fin δ.dim → ℂ) (E ⊗[ℂ] (Fin κ.dim → ℂ)), Function.Injective i := by
  let D₀ := corestrictRationalComodule (ρ) δ.action
  letI := D₀
  letI := cE
  letI := cL
  letI := tensor ℂ B E L
  intro F hF
  obtain ⟨κ, j, hj⟩ := C.exists_nonzero_restriction_to_compactType
    (E := E) (W := Fin δ.dim → ℂ) hdeg cL F.toLinearMap hF
  let cK := corestrictRationalComodule (ρ) κ.action
  letI := cK
  letI := tensor ℂ B E (Fin κ.dim → ℂ)
  let F' := F.comp (Hom.tensorMap (Hom.id ℂ B E) j)
  have hF' : F'.toLinearMap ≠ 0 := hj
  have hFsurj : Function.Surjective F' := by
    rcases C.simple_corestrict_of_degree_zero hdeg δ F'.range with hb | ht
    · exfalso
      apply hF'
      apply LinearMap.ext
      intro w
      exact TauCeti.Subcomodule.mem_bot.mp (hb ▸ F'.mem_range_self w)
    · intro x
      exact Hom.mem_range.mp (ht.symm ▸ TauCeti.Subcomodule.mem_top x)
  let e : ULift.{u} (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI := transport D₀ e
  let liftδ := comoduleInverse e (transportHom D₀ e).map_coact
  have hsurj : Function.Surjective liftδ := e.symm.surjective
  have hinj : Function.Injective liftδ := e.symm.injective
  obtain ⟨j', hj'⟩ := C.levi_isLinearlyReductive _ _ (liftδ.comp F') (hsurj.comp hFsurj)
  have hj'inj : Function.Injective j' := Function.LeftInverse.injective
    (show Function.LeftInverse (liftδ.comp F') j' from hj')
  refine ⟨κ, ⟨j, ?_⟩, j'.comp liftδ, hj'inj.comp hinj⟩
  intro hz
  apply hj
  rw [hz, TensorProduct.map_zero_right, LinearMap.comp_zero]

private theorem radical_positive_map (L : Representations.{u} Q.leviPair) (n : ℕ) :
    let E := Q.radicalEnvelopingPositive n
    letI := Q.radicalEnvelopingPositiveCoaction C.leviPoints C.leviConnected n
    letI := L.coaction
    letI := tensor ℂ B E L.V
    letI := (Q.oppositeInducedPair L).coaction
    ∃ f : Hom ℂ B (E ⊗[ℂ] L.V) (Q.oppositeInducedPair L).V,
      f.toLinearMap = Q.radicalEnvelopingPositiveToInduced L.action n := by
  letI := Q.radicalEnvelopingPositiveCoaction C.leviPoints C.leviConnected n
  letI := L.coaction
  letI := tensor ℂ B (Q.radicalEnvelopingPositive n) L.V
  letI := (Q.oppositeInducedPair L).coaction
  exact ⟨⟨Q.radicalEnvelopingPositiveToInduced L.action n, Q.radicalEnvelopingPositiveToInduced_colinear C.leviPoints C.leviConnected L n⟩, rfl⟩

private theorem corestricted_nonzero_hom
    (X : Representations.{u} P.pairCoordinates)
    (δ : CompactType A₀) (hδ : δ.Occurs X.coaction) :
    letI := corestrictRationalComodule (ρ) δ.action
    letI := ((R).obj X).coaction
    ∃ f : Hom ℂ B (Fin δ.dim → ℂ) ((R).obj X).V, f.toLinearMap ≠ 0 := by
  letI := δ.action
  letI := X.coaction
  obtain ⟨f₀,hf₀⟩ := hδ
  letI := corestrictRationalComodule (ρ) δ.action
  letI := ((R).obj X).coaction
  have e := restrictCompact_coaction Q.compactPairRestriction X
  let f := corestrictHom (ρ) f₀
  exact ⟨homAlongCoaction (U := Fin δ.dim → ℂ) (V := X.V)
    (a := corestrictRationalComodule (ρ) δ.action)
    (b := corestrictRationalComodule (ρ) X.coaction) rfl e.symm f,hf₀⟩

set_option maxHeartbeats 360000 in
private theorem lifted_grading_vector
    (hdeg : Q.degree = 0) (O W : Representations.{u} Q.ambientPair)
    (p : O ⟶ W) (hp : Function.Surjective (linearMap p))
    (δ : CompactType A₀) (η : C.Weight) (hη : D.IsHighestWeight δ η)
    (hδ : letI := corestrictRationalComodule (ρ) δ.action
          letI := W.coaction
          ∃ f : Hom ℂ B (Fin δ.dim → ℂ) W.V, f.toLinearMap ≠ 0) :
    letI := corestrictRationalComodule (ρ) δ.action
    letI := O.coaction
    ∃ (v : O.V) (r : Hom ℂ B O.V (Fin δ.dim → ℂ)),
      O.action (Q.grading : 𝔤) v = η C.compactGrading • v ∧ r v ≠ 0 := by
  let D₀ := corestrictRationalComodule (ρ) δ.action
  letI := D₀
  letI := W.coaction
  letI := O.coaction
  obtain ⟨f,hf⟩ := hδ
  have hfi := simple_hom_injective D₀ W.coaction (C.simple_corestrict_of_degree_zero hdeg δ) f hf
  obtain ⟨r, hr⟩ := C.exists_rational_retraction D₀ W.coaction f hfi
  let P₀ := toComoduleHom (morphism_intertwines p)
  obtain ⟨g, hg⟩ := postcompose_surjective C.levi_isLinearlyReductive P₀ hp f
  obtain ⟨v, hv⟩ : ∃ v : Fin δ.dim → ℂ, v ≠ 0 := by
    letI := δ.simple.1
    exact exists_ne 0
  let t := C.tangent C.compactGrading
  have ht : Q.ambientPair.inclusion t = (Q.grading : 𝔤) :=
    (DFunLike.congr_fun Q.levi_inclusion t).symm.trans
      ((C.tangent_eq C.compactGrading).trans
        ((C.include_eq C.compactGrading).symm.trans (congrArg Subtype.val C.grading_eq)))
  have ht' : (Q.compactLieAtLeviGroup C.ambientPoints).inclusion t = Q.compactGradingElement :=
    Subtype.ext ((DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion C.ambientPoints) t).trans ht)
  have hD : lieAction (Fin δ.dim → ℂ) t v = η C.compactGrading • v := by
    have he := C.corestricted_compactType_differential δ t v
    rw [ht'] at he
    exact he.symm.trans (C.compactType_grading_scalar_of_degree_zero hdeg δ η hη v)
  have he : O.action (Q.grading : 𝔤) (g v) = η C.compactGrading • g v := by
    rw [← ht]
    exact (LinearMap.congr_fun (O.differential t) (g v)).trans
      ((differential_natural t g v).trans
        ((congrArg g hD).trans (g.toLinearMap.map_smul _ _)))
  refine ⟨g v,r.comp P₀,he,?_⟩
  have hv' : r (P₀ (g v)) = v := (congrArg r (DFunLike.congr_fun hg v)).trans (hr v)
  exact fun z ↦ hv (hv'.symm.trans z)

set_option maxHeartbeats 360000 in
private theorem positive_tensor_lift
    (hdeg : Q.degree = 0) (L : Representations.{u} Q.leviPair) (s : ℂ)
    (hs : ∀ v, L.action Q.gradingInLevi v = s • v)
    (δ : CompactType A₀) (u : ℂ) (hgr : u ≠ s)
    (v : (Q.oppositeInducedPair L).V)
    (he : (Q.oppositeInducedPair L).action (Q.grading : 𝔤) v = u • v) :
    letI := corestrictRationalComodule (ρ) δ.action
    letI := (Q.oppositeInducedPair L).coaction
    ∀ r : Hom ℂ B (Q.oppositeInducedPair L).V (Fin δ.dim → ℂ), r v ≠ 0 →
    ∃ (n : ℕ) (κ : CompactType A₀),
      letI := corestrictRationalComodule (ρ) δ.action
      letI := corestrictRationalComodule (ρ) κ.action
      letI := L.coaction
      let E := Q.radicalEnvelopingPositive n
      letI := Q.radicalEnvelopingPositiveCoaction C.leviPoints C.leviConnected n
      letI := tensor ℂ B E (Fin κ.dim → ℂ)
      (∃ f : Hom ℂ B (Fin κ.dim → ℂ) L.V, f.toLinearMap ≠ 0) ∧
        ∃ i : Hom ℂ B (Fin δ.dim → ℂ) (E ⊗[ℂ] (Fin κ.dim → ℂ)), Function.Injective i := by
  letI := corestrictRationalComodule (ρ) δ.action
  letI := (Q.oppositeInducedPair L).coaction
  intro r hv
  obtain ⟨n,x,hx⟩ := Q.exists_radicalEnvelopingPositive_preimage_of_eigenvector
    L.action s hs u hgr v he
  let E := Q.radicalEnvelopingPositive n
  let cE := Q.radicalEnvelopingPositiveCoaction C.leviPoints C.leviConnected n
  letI := cE
  letI := L.coaction
  letI := tensor ℂ B E L.V
  obtain ⟨Aₙ, hA⟩ := C.radical_positive_map L n
  let F := r.comp Aₙ
  have hFx : F x = r v := congrArg r ((LinearMap.congr_fun hA x).trans hx)
  have hF : F.toLinearMap ≠ 0 := fun hz ↦ hv (hFx.symm.trans (LinearMap.congr_fun hz x))
  exact ⟨n,C.compact_tensor_section_of_degree_zero hdeg δ cE L.coaction F hF⟩

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 320000 in
/-- A compact type of higher grading in a degree-zero opposite
comparison quotient has a rational section into a bounded space of
positive radical words tensored with a single inducing compact type. -/
theorem exists_degreeZero_higherType_tensorLift
    (hdeg : Q.degree = 0) (Z : Representations.{u} Q.leviPair) (s : ℂ)
    (hs : ∀ v, (Q.normalizedLevi Z).action Q.gradingInLevi v = s • v)
    (X : Representations.{u} P.pairCoordinates)
    (p : Q.oppositeInducedPair (Q.normalizedLevi Z) ⟶ (R).obj X)
    (hp : Function.Surjective (linearMap p))
    (δ : CompactType A₀) (η : C.Weight) (hη : D.IsHighestWeight δ η)
    (hδ : δ.Occurs X.coaction) (hgr : η C.compactGrading ≠ s) :
    ∃ (n : ℕ) (κ : CompactType A₀),
      letI := corestrictRationalComodule (ρ) δ.action
      letI := corestrictRationalComodule (ρ) κ.action
      letI := (Q.normalizedLevi Z).coaction
      let E := Q.radicalEnvelopingPositive n
      letI := Q.radicalEnvelopingPositiveCoaction C.leviPoints C.leviConnected n
      letI := tensor ℂ B E (Fin κ.dim → ℂ)
      (∃ f : Hom ℂ B (Fin κ.dim → ℂ) (Q.normalizedLevi Z).V, f.toLinearMap ≠ 0) ∧
        ∃ i : Hom ℂ B (Fin δ.dim → ℂ) (E ⊗[ℂ] (Fin κ.dim → ℂ)), Function.Injective i := by
  let L := Q.normalizedLevi Z
  letI := corestrictRationalComodule (ρ) δ.action
  letI := (Q.oppositeInducedPair L).coaction
  obtain ⟨v,r,he,hv⟩ := C.lifted_grading_vector hdeg _ _ p hp δ η hη
    (corestricted_nonzero_hom (Q := Q) X δ hδ)
  exact C.positive_tensor_lift hdeg L s hs δ _ hgr v he r hv

set_option maxHeartbeats 800000 in
/-- An occurring compact type of higher grading has highest weight equal
to an inducing compact highest weight plus a nonempty sum of positive
nilradical roots. The initial type occurs as a subrepresentation of the
entire determinant-normalized coefficient. -/
theorem exists_degreeZero_positiveRootDisplacement
    (hdeg : Q.degree = 0) (Z : Representations.{u} Q.leviPair) (s : ℂ)
    (hs : ∀ v, (Q.normalizedLevi Z).action Q.gradingInLevi v = s • v)
    (X : Representations.{u} P.pairCoordinates)
    (p : Q.oppositeInducedPair (Q.normalizedLevi Z) ⟶ (R).obj X)
    (hp : Function.Surjective (linearMap p))
    (δ : CompactType A₀) (η : C.Weight) (hη : D.IsHighestWeight δ η)
    (hδ : δ.Occurs X.coaction) (hgr : η C.compactGrading ≠ s) :
    ∃ (κ : CompactType A₀) (γ : C.Weight) (roots : List Q.RadicalRoot),
      D.IsHighestWeight κ γ ∧ roots ≠ [] ∧
      η = γ + (roots.map fun α ↦ C.root α.val).sum ∧
      letI := corestrictRationalComodule (ρ) κ.action
      letI := (Q.normalizedLevi Z).coaction
      ∃ f : Hom ℂ B (Fin κ.dim → ℂ) (Q.normalizedLevi Z).V, f.toLinearMap ≠ 0 := by
  obtain ⟨n, κ, ⟨f, hf⟩, j, hj⟩ :=
    C.exists_degreeZero_higherType_tensorLift hdeg Z s hs X p hp δ η hη hδ hgr
  obtain ⟨I, b, words, hwords⟩ := Q.exists_radicalEnvelopingPositive_weight_basis n
  let E := Q.radicalEnvelopingPositive n
  let cE := Q.radicalEnvelopingPositiveCoaction C.leviPoints C.leviConnected n
  let cδ := corestrictRationalComodule (ρ) δ.action
  let cκ := corestrictRationalComodule (ρ) κ.action
  let T := P.compactTypeGKModule C.ambientPoints δ
  let M := P.compactTypeGKModule C.ambientPoints κ
  let iL := LieSubalgebra.inclusion (Q.compactLie_le_levi_of_degree_zero C.ambientPoints hdeg)
  let d := (Q.radicalEnvelopingPositiveAction n).comp iL
  let β (a : I) : C.Weight := (Q.radicalWordWeight (words a)).comp C.includeCompact
  letI := cE
  letI := cκ
  letI := cδ
  letI := tensor ℂ B E (Fin κ.dim → ℂ)
  have hρ : Function.Bijective Q.restriction :=
    ⟨Q.restriction_injective_of_degree_zero C.ambientPoints C.ambientConnected hdeg,
      Q.restriction_surjective⟩
  have htang := Q.compactLieAtLeviGroup_full_of_restriction_bijective C.ambientPoints hρ
  have hLie (x : P.k) (v : Fin δ.dim → ℂ) :
      diagonalTensorLieAction d M.action x (j v) = j (T.action x v) := by
    obtain ⟨t, rfl⟩ := htang x
    let x := (Q.compactLieAtLeviGroup C.ambientPoints).inclusion t
    have hx : Q.leviPair.inclusion t = iL x := by
      apply Subtype.ext
      exact (DFunLike.congr_fun Q.levi_inclusion t).trans
        (DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion C.ambientPoints) t).symm
    have hE (a : E) : lieAction E t a = d x a := by
      rw [Q.radicalEnvelopingPositiveCoaction_differential C.leviPoints C.leviConnected n, hx]
      rfl
    have hM (w : Fin κ.dim → ℂ) : lieAction (Fin κ.dim → ℂ) t w = M.action x w :=
      (C.corestricted_compactType_differential κ t w).symm
    have hT : lieAction (Fin δ.dim → ℂ) t v = T.action x v :=
      (C.corestricted_compactType_differential δ t v).symm
    have hdiag (w : E ⊗[ℂ] (Fin κ.dim → ℂ)) :
        lieAction (E ⊗[ℂ] (Fin κ.dim → ℂ)) t w = diagonalTensorLieAction d M.action x w := by
      induction w using TensorProduct.induction_on with
      | zero =>
        exact (lieAction (E ⊗[ℂ] (Fin κ.dim → ℂ)) t).map_zero.trans
          (diagonalTensorLieAction d M.action x).map_zero.symm
      | add a b ha hb =>
        exact ((lieAction (E ⊗[ℂ] (Fin κ.dim → ℂ)) t).map_add a b).trans
          ((congrArg₂ (· + ·) ha hb).trans ((diagonalTensorLieAction d M.action x).map_add a b).symm)
      | tmul a w =>
        refine (differential_tensor t a w).trans ?_
        refine Eq.trans ?_ (diagonalTensorLieAction_tmul d M.action x a w).symm
        exact congrArg₂ (· + ·) (congrArg (fun z ↦ z ⊗ₜ[ℂ] w) (hE a))
          (congrArg (fun z ↦ a ⊗ₜ[ℂ] z) (hM w))
    change diagonalTensorLieAction d M.action x (j v) = j (T.action x v)
    rw [← hdiag, ← hT]
    exact differential_natural t j v
  have hb (i : I) (H : D.h) : d (H : P.k) (b i) = β i H • b i := by
    have hH : iL (H : P.k) = LieSubalgebra.inclusion Q.cartan_le_levi (C.includeCompact H) :=
      Subtype.ext (C.include_eq H).symm
    change Q.radicalEnvelopingPositiveAction n (iL (H : P.k)) (b i) = _
    rw [hH]
    exact (hwords i).2.2 (C.includeCompact H)
  obtain ⟨v, hv, hcart, hpos⟩ := (P.compactTypeGKModule_highest_iff C.ambientPoints D δ η).mp hη
  have htv : j v ≠ 0 := fun h ↦ hv (hj (h.trans (map_zero j.toLinearMap).symm))
  obtain ⟨i, w, hw, hwc, hwp⟩ :=
    exists_highestWeight_tensor_coefficient_of_basis D.h D.positiveElement
      (fun α x hx ↦ C.compactRootSpace_lie_eq_smul α hx D.positiveElement)
      d M.action b β hb η (j v) htv
      (fun H ↦ (hLie H v).trans ((congrArg j (hcart H)).trans (j.toLinearMap.map_smul _ _)))
      (fun Y ↦ (hLie Y v).trans ((congrArg j (hpos Y)).trans j.toLinearMap.map_zero))
  refine ⟨κ, η - β i, words i, ?_, (hwords i).1, ?_, ⟨f, hf⟩⟩
  · exact (P.compactTypeGKModule_highest_iff C.ambientPoints D κ (η - β i)).mpr
      ⟨w, hw, hwc, hwp⟩
  · have hβ : β i = ((words i).map fun α ↦ C.root α.val).sum := by
      apply LinearMap.ext
      intro H
      change Q.radicalWordWeight (words i) (C.includeCompact H) =
        ((words i).map fun α ↦ C.root α.val).sum H
      induction words i with
      | nil => rfl
      | cons α l ih =>
        simpa only [ProperThetaStableParabolic.radicalWordWeight, List.map_cons, List.sum_cons,
          LinearMap.add_apply, BottomLayerCartan.root, LinearMap.comp_apply] using
          congrArg (fun z ↦ (Q.C.rootSystem.root α.val) (C.includeCompact H) + z) ih
    rw [← hβ, sub_add_cancel]


end ClassicalFPP.BottomLayerCartan
