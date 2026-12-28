import ClassicalFPP.SelectedBottomLayerIsotypic
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer

noncomputable section

set_option quotPrecheck false

open CategoryTheory ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct MonoidAlgebra

namespace ClassicalFPP

universe u

namespace CompactType

variable {A₀ U V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  (δ : CompactType A₀) (c : RationalRepresentation A₀ U) (d : RationalRepresentation A₀ V)

local notation "A" => ℂ ⊗[ℝ] A₀

end CompactType

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q) {X : Langlands.HarishChandra.HC.{u} ρX.pair}
  {L : Representations.{u} Q.leviPair} (F : ABPTV.BottomLayerSubquotient Q L X)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "I" => Q.rightCohomologicalInduction Q.degree L
local notation "β" => Q.rightCohomologicalInductionBottomLayerMap C.ambientPoints L C.leviPoints
local notation "hK" => P.compactLiePair_full C.ambientPoints

include C in
/-- An ambient isotypic vector in the selected source stays in that
isotypic space after passage to the selected quotient. -/
theorem ABPTV.BottomLayerSubquotient.quotient_mem_isotypic_of_inclusion
    (hred : IsLinearlyReductive.{u} A) (δ : CompactType A₀) (v : F.source.V)
    (hv : linearMap F.inclusion v ∈ δ.isotypic (I).coaction) :
    linearMap F.quotient v ∈ δ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction := by
  letI := F.source.coaction
  letI := (I).coaction
  letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
  let j := toComoduleHom (morphism_intertwines F.inclusion)
  let q := toComoduleHom (morphism_intertwines F.quotient)
  have he := δ.rational_isotypic_eq_comap_of_injective F.source.coaction (I).coaction
    C.ambientPoints hred j F.injective
  have hm : v ∈ δ.isotypic F.source.coaction :=
    he.symm ▸ (show v ∈ (δ.isotypic (I).coaction).comap j.toLinearMap from hv)
  exact (δ.rational_isotypic_le_comap F.source.coaction (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction q) hm

/-- If the bottom-layer map contains the given ambient isotypic space,
then the whole isotypic space of every selected quotient is in its
bottom-layer image. -/
theorem ABPTV.BottomLayerSubquotient.isotypic_le_bottomLayerImage_of_ambient
    (hred : IsLinearlyReductive.{u} A) (δ : CompactType A₀)
    (h : δ.isotypic (I).coaction ≤ (linearMap (β)).range) :
    δ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction ≤ F.bottomLayerImage C.ambientPoints C.leviPoints := by
  letI := δ.action
  letI := F.source.coaction
  letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
  letI := (I).coaction
  apply iSup_le
  intro f
  obtain ⟨g, hg⟩ := postcompose_surjective hred
    (toComoduleHom (morphism_intertwines F.quotient)) F.surjective f
  rintro _ ⟨t, rfl⟩
  let c := (toComoduleHom (morphism_intertwines F.inclusion)).comp g
  have hc : linearMap F.inclusion (g t) ∈ δ.isotypic (I).coaction :=
    (le_iSup (fun f : TauCeti.Comodule.Hom ℂ A (Fin δ.dim → ℂ) (I).V ↦
      f.toLinearMap.range) c) ⟨t, rfl⟩
  exact ⟨g t, h hc, DFunLike.congr_fun hg t⟩

set_option backward.isDefEq.respectTransparency false in
/-- Surjectivity of the compact multiplicity map at the prescribed type
gives the full isotypic space in the selected bottom-layer image. -/
theorem ABPTV.BottomLayerSubquotient.isotypic_le_bottomLayerImage_of_compactHom
    (hred : IsLinearlyReductive.{u} A) (δ : CompactType A₀)
    (hs : ∀ f : P.compactTypePairLift C.ambientPoints δ ⟶ _,
      ∃ g : P.compactTypePairLift C.ambientPoints δ ⟶ _, g ≫ (β) = f) :
    δ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction ≤ F.bottomLayerImage C.ambientPoints C.leviPoints := by
  apply F.isotypic_le_bottomLayerImage_of_ambient C hred δ
  let T := P.compactTypePairLift C.ambientPoints δ
  let e : ULift.{u} (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI := δ.action
  letI := (I).coaction
  letI : TauCeti.Comodule ℂ A (ULift.{u} (Fin δ.dim → ℂ)) := transport δ.action e
  let eH := transportHom δ.action e
  apply iSup_le
  intro f
  rintro _ ⟨t, rfl⟩
  let J := (restrictLieFunctor P.k.incl (P.compactLiePair_inclusion C.ambientPoints)
    (P.compactLiePair_adjoint C.ambientPoints)).obj (I)
  letI : TauCeti.Comodule ℂ A T.V := T.coaction
  letI : TauCeti.Comodule ℂ A J.V := J.coaction
  have hT : T.coaction = transport δ.action e :=
    P.compactRationalModule_coaction C.ambientPoints (transport δ.action e)
  have hJ : J.coaction = (I).coaction :=
    inflate_coaction P.k.incl (P.compactLiePair_inclusion C.ambientPoints)
      (P.compactLiePair_adjoint C.ambientPoints) (I)
  let fT : TauCeti.Comodule.Hom ℂ A T.V J.V :=
    homAlongCoaction hT.symm hJ.symm (f.comp eH)
  let ek := fullCompactHomEquiv (hK) T J
  let k : T ⟶ J := ek.symm fT
  obtain ⟨l, hl⟩ := hs k
  let w : T.V := e.symm t
  have he : linearMap (β) (linearMap l w) = linearMap k w := by
    simpa only [linearMap_comp, LinearMap.comp_apply] using
      LinearMap.congr_fun (congrArg linearMap hl) w
  have hk : ek k = fT := ek.apply_symm_apply fT
  have hv : linearMap k w = f (e w) := (DFunLike.congr_fun hk w).trans rfl
  exact ⟨linearMap l w, he.trans (hv.trans (congrArg (fun x ↦ f x) (e.apply_symm_apply t)))⟩

/-- A matched highest weight belongs to the actual bottom layer of every
realization in which it survives. This argument uses no invariant form. -/
theorem ABPTV.BottomLayerSubquotient.isotypic_le_bottomLayerImage_of_highestWeight
    {ι κ : Type u} [DecidableEq ι] [DecidableEq κ]
    (T : ι → TauCeti.Subcoalgebra ℂ A)
    (hT : DirectSum.IsInternal (fun i ↦ (T i).toSubmodule))
    (hTfin : ∀ i, FiniteDimensional ℂ (T i).toSubmodule)
    (S : κ → TauCeti.Subcoalgebra ℂ B)
    (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
    (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
    (i₀ : ι) (hi₀ : (T i₀).toSubmodule = ℂ ∙ (1 : A))
    (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
    (lam : Module.Dual ℂ Q.C.h) (hL : Q.HasLeviInfinitesimalCharacter L lam)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs L.coaction) :
    δ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction ≤ F.bottomLayerImage C.ambientPoints C.leviPoints := by
  let H := P.compactTypePairLift C.ambientPoints δ
  let e : ULift.{u} (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ H.V := Module.Finite.equiv e.symm
  obtain ⟨v, hv, hcart, hpos⟩ := P.compactTypePairLift_highest C.ambientPoints D δ _ hδ
  obtain ⟨ε⟩ := Q.compactLeviDeterminantLine_nonempty_scalarEquiv C.ambientPoints
  letI := C.rightBottomLayer_compactHom_map_isIso T hT hTfin S hS hSfin
    i₀ hi₀ j₀ hj₀ ε L lam hL τ ξ hτ hocc H
    (P.compactTypePairLift_irreducible C.ambientPoints δ) v hv hcart hpos
  apply F.isotypic_le_bottomLayerImage_of_compactHom C
    (CompactHecke.isLinearlyReductive_of_coalgebra_decomposition T hT i₀ hi₀ C.ambientPoints) δ
  exact (ConcreteCategory.bijective_of_isIso
    (((linearCoyoneda ℂ _).obj (Opposite.op H)).map (β))).surjective

end ClassicalFPP
