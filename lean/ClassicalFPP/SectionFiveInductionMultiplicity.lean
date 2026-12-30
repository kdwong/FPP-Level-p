import ClassicalFPP.OrdinaryAlgebraicCharacterTwist
import ClassicalFPP.AlgebraicKnappStein
import ClassicalFPP.HarishChandraSubquotients
import ClassicalFPP.SelectedDetectingDimension

/-! The inducing evaluation and the compact multiplicity of an image in Section 5. -/

noncomputable section

open CategoryTheory LieAlgebra Representation
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

section CoefficientShift

set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem coefficientShift_coaction {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L)
    (χ ψ : PairCharacter N.parabolicData.parabolicPair)
    (ξ : PairCharacter L) (Z : Representations.{0} L)
    (hχ : (χ.value : B) = 1) (hψ : (ψ.value : B) = 1) (hξ : (ξ.value : B) = 1) :
    let W := pairCharacterTwist χ (N.inflationFunctor.obj Z)
    let W' := pairCharacterTwist ψ (N.inflationFunctor.obj (pairCharacterTwist ξ Z))
    @Eq (TauCeti.Comodule ℂ B Z.V) W.coaction W'.coaction := by
  intro W W'
  let Z' := pairCharacterTwist ξ Z
  exact (N.parameterFibre_coaction_eq χ Z hχ).trans
    ((N.parameterFibre_coaction_eq ψ Z' hψ).trans
      (OrdinaryInduction.NormalizedData.twist_coaction_of_compact_value_one ξ Z hξ)).symm

private theorem coefficientShift_action {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L)
    (χ ψ : PairCharacter N.parabolicData.parabolicPair)
    (ξ : PairCharacter L) (Z : Representations.{0} L)
    (hd : ∀ v, χ.differential v =
      ξ.differential (N.parabolicData.projection v) + ψ.differential v) :
    let W := pairCharacterTwist χ (N.inflationFunctor.obj Z)
    let W' := pairCharacterTwist ψ (N.inflationFunctor.obj (pairCharacterTwist ξ Z))
    ∀ (v : N.parabolicData.parabolic) (z : Z.V),
      (show Z.V from W.action v z) = (show Z.V from W'.action v z) := by
  intro W W' v z
  let Z' := pairCharacterTwist ξ Z
  let p := N.parabolicData.projection v
  have hz : (show Z.V from Z'.action p z) = Z.action p z + ξ.differential p • z :=
    pairCharacterTwist_action ξ Z p z
  refine (N.parameterFibre_action χ Z v z).trans (Eq.trans ?_
    (N.parameterFibre_action ψ Z' v z).symm)
  change Z.action p z + (N.halfDensity.differential v + χ.differential v) • z =
    (show Z.V from Z'.action p z) + (N.halfDensity.differential v + ψ.differential v) • z
  rw [hz, hd, add_assoc, ← add_smul, add_left_comm (ξ.differential p)]

theorem identity_colinear_of_coaction_eq {B V : Type} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup V] [Module ℂ V] {c d : TauCeti.Comodule ℂ B V} (he : c = d) :
    d.coact.comp LinearMap.id = (LinearMap.id.rTensor B).comp c.coact := by
  rw [he, LinearMap.comp_id, LinearMap.rTensor_id, LinearMap.id_comp]

private theorem coefficientShift_fibre {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L)
    (χ ψ : PairCharacter N.parabolicData.parabolicPair)
    (ξ : PairCharacter L) (Z : Representations.{0} L)
    (hχ : (χ.value : B) = 1) (hψ : (ψ.value : B) = 1) (hξ : (ξ.value : B) = 1)
    (hd : ∀ v, χ.differential v =
      ξ.differential (N.parabolicData.projection v) + ψ.differential v) :
    let W := pairCharacterTwist χ (N.inflationFunctor.obj Z)
    let W' := pairCharacterTwist ψ (N.inflationFunctor.obj (pairCharacterTwist ξ Z))
    ∃ a : W ≅ W', ∀ z : Z.V, Representations.linearMap a.hom z = z := by
  intro W W'
  let Z' := pairCharacterTwist ξ Z
  have hc := coefficientShift_coaction N χ ψ ξ Z hχ hψ hξ
  have ha := coefficientShift_action N χ ψ ξ Z hd
  let a : W ≅ W' := Representations.isoOfLinearEquiv (LinearEquiv.refl ℂ Z.V)
    ⟨ha, identity_colinear_of_coaction_eq hc⟩
  exact ⟨a, fun _ ↦ rfl⟩


private theorem induced_counit_natural {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    {W W' : Representations.{0} N.parabolicData.parabolicPair}
    (a : W ≅ W') :
    let C := RationalCoinduction.lieCoinductionFunctor N.parabolicData.parabolic
      N.parabolicData.ambientPair N.parabolicData.parabolicPair N.parabolicData.ambient_bracket
      N.parabolicData.parabolic_adjoint N.parabolicData.parabolic_inclusion
    let r := N.parabolicData.compact.coordinate.toLinearMap
    let F := C ⋙ Representations.zuckermanFunctor hP r
    ∀ x : (F.obj W).V,
      RationalCoinduction.evaluation.{0,0,0} N.parabolicData.parabolic W' N.parabolicData.ambient_bracket
        ((C.obj W').zuckermanCounit hP r (Representations.linearMap (F.mapIso a).hom x)) =
      Representations.linearMap a.hom
        (RationalCoinduction.evaluation.{0,0,0} N.parabolicData.parabolic W N.parabolicData.ambient_bracket
          ((C.obj W).zuckermanCounit hP r x)) := by
  intro C r F x
  have hb := RationalCoinduction.lieCoinduction_map_counit
    N.parabolicData.parabolic N.parabolicData.ambientPair
    N.parabolicData.parabolicPair N.parabolicData.ambient_bracket
    N.parabolicData.parabolic_adjoint N.parabolicData.parabolic_inclusion a.hom
  have hz := Representations.IsZuckerman.counit_map
    (Representations.isZuckerman_zuckermanModule (C.obj W) hP r)
    (Representations.isZuckerman_zuckermanModule (C.obj W') hP r) (C.map a.hom)
  exact (congrArg (RationalCoinduction.evaluation.{0, 0, 0}
    N.parabolicData.parabolic W' N.parabolicData.ambient_bracket)
      (LinearMap.congr_fun hz x)).trans
        (LinearMap.congr_fun hb ((C.obj W).zuckermanCounit hP r x))



/-- Moving the differential of a compactly trivial character into the
Levi representation preserves the inducing evaluation. -/
theorem parameterIso_of_coefficientShift {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ ψ : PairCharacter N.parabolicData.parabolicPair)
    (ξ : PairCharacter L) (Z : Representations.{0} L)
    (hχ : (χ.value : B) = 1) (hψ : (ψ.value : B) = 1) (hξ : (ξ.value : B) = 1)
    (hd : ∀ v, χ.differential v =
      ξ.differential (N.parabolicData.projection v) + ψ.differential v) :
    ∃ e : (N.parameterFunctor χ hP).obj Z ≅
        (N.parameterFunctor ψ hP).obj (pairCharacterTwist ξ Z),
      (N.parameterEvaluation hP ψ (pairCharacterTwist ξ Z)).comp
        (Representations.linearMap e.hom) = N.parameterEvaluation hP χ Z := by
  refine (coefficientShift_fibre N χ ψ ξ Z hχ hψ hξ hd).elim fun a he ↦ ?_
  let C := RationalCoinduction.lieCoinductionFunctor N.parabolicData.parabolic
    N.parabolicData.ambientPair N.parabolicData.parabolicPair N.parabolicData.ambient_bracket
    N.parabolicData.parabolic_adjoint N.parabolicData.parabolic_inclusion
  let r := N.parabolicData.compact.coordinate.toLinearMap
  let F := C ⋙ Representations.zuckermanFunctor hP r
  refine ⟨F.mapIso a, ?_⟩
  refine LinearMap.ext fun x ↦ ?_
  exact (induced_counit_natural N hP a x).trans (he _)

end CoefficientShift

set_option maxHeartbeats 2500000 in
/-- The image multiplicity is computed before the complementary factor,
which is injective on the detecting multiplicity space. -/
theorem compactImageDimension {A g K : Type} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] [Group K] {P : GKCoordinates A g} [P.Presentation]
    (κ : K →* WithConv (A →ₐ[ℂ] ℂ))
    (hsep : SeparatingPointFamily (fun k ↦ (κ k).ofConv))
    {d : ℕ} (τ : TauCeti.Comodule ℂ A (Fin d → ℂ))
    (V M O Y : Representations.{0} P)
    [Representation.IsIrreducible ((pointRepresentation τ).comp κ)]
    [IsSemisimpleRepresentation ((pointRepresentation V.coaction).comp κ)]
    (a : V ⟶ O) (b : V ⟶ M) (c : M ⟶ O)
    (hLong : a = b ≫ c) (e : Representations.intertwinerImage a ≅ Y) :
    letI := τ
    letI := V.coaction
    letI := M.coaction
    letI := O.coaction
    letI := Y.coaction
    let D := RationalComodule.postcompose (U := Fin d → ℂ)
      (Representations.toComoduleHom (Representations.morphism_intertwines b))
    let C := RationalComodule.postcompose (U := Fin d → ℂ)
      (Representations.toComoduleHom (Representations.morphism_intertwines c))
    let ν := (pointRepresentation τ).comp κ
    let ρY := (pointRepresentation Y.coaction).comp κ
    Function.Injective C →
    Module.Finite ℂ (TauCeti.Comodule.Hom ℂ A (Fin d → ℂ) Y.V) →
    FiniteDimensional ℂ (isotypic ν ρY) ∧
      Module.finrank ℂ (isotypic ν ρY) =
        Module.finrank ℂ D.range * Module.finrank ℂ (Fin d → ℂ) := by
    classical
    letI := τ
    letI := V.coaction
    letI := M.coaction
    letI := O.coaction
    letI := Y.coaction
    intro D C ν ρY hC hfin
    letI : ∀ (V W : Type) [AddCommGroup V] [Module ℂ V]
        [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ A V]
        [TauCeti.Comodule ℂ A W],
        AddCommGroup (TauCeti.Comodule.Hom ℂ A V W) :=
      fun _ _ _ _ _ _ _ _ ↦ Module.addCommMonoidToAddCommGroup ℂ
    let ρV := (pointRepresentation V.coaction).comp κ
    let ρO := (pointRepresentation O.coaction).comp κ
    letI := hfin
    letI : FiniteDimensional ℂ (Representation.IntertwiningMap ν (ρY)) :=
      Module.Finite.equiv (restrictionHomEquiv κ hsep τ Y.coaction)
    let L := IntertwiningMap.llcomp ν ρV ρO (Representations.restrictMorphism κ a)
    let R := (restrictionHomEquiv κ hsep τ V.coaction).symm
    let S := (restrictionHomEquiv κ hsep τ O.coaction).symm
    have hFactor : S.toLinearMap.comp L =
        C.comp (D.comp R.toLinearMap) := by
      refine LinearMap.ext fun f ↦ ?_
      refine TauCeti.Comodule.Hom.ext fun z ↦ ?_
      exact LinearMap.congr_fun (congrArg Representations.linearMap hLong) (f z)
    let eImage := (Representations.intertwinerImageRestrictEquiv κ a).trans
      (IntertwiningMap.ofBijective (Representations.restrictMorphism κ e.hom)
        (Representations.forgetLinear.mapIso e).toLinearEquiv.bijective)
    have hdim := selected_detecting_dimension_of_sorted_factorization_of_imageFinite
      ν (ρY) L D C R S
      (selectedImageMultiplicityEquiv ν (Representations.restrictMorphism κ a) eImage)
      hFactor hC.injOn
    exact hdim

end ClassicalFPP.SectionFive
