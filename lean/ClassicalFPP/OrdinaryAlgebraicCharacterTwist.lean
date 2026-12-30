import ClassicalFPP.OrdinaryTrivialTwists
import ClassicalFPP.OrdinaryCompactReciprocity
import SharedGK.CharacterTwists.CharacterAdjunction

/-! Character twisting of algebraic induction with its specified counit. -/

noncomputable section

open CategoryTheory

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

universe u

variable {A B g h : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing h] [LieAlgebra ℂ h] {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]

private theorem equiv_of_inducing_evaluations
    (j : h →ₗ⁅ℂ⁆ g) (r : A →ₗ[ℂ] B)
    (S T : Representations.{u} P) (W Z : Representations.{u} Q)
    (ε : S.V →ₗ[ℂ] W.V) (η : T.V →ₗ[ℂ] Z.V)
    (he : Representations.IntertwinesRestriction j r S W ε)
    (hη : Representations.IntertwinesRestriction j r T Z η)
    (hS : ∀ (X : Representations.{u} P) (f : X.V →ₗ[ℂ] W.V),
      Representations.IntertwinesRestriction j r X W f →
      ∃! F : X.V →ₗ[ℂ] S.V, X.Intertwines S F ∧ ε.comp F = f)
    (hT : ∀ (X : Representations.{u} P) (f : X.V →ₗ[ℂ] Z.V),
      Representations.IntertwinesRestriction j r X Z f →
      ∃! F : X.V →ₗ[ℂ] T.V, X.Intertwines T F ∧ η.comp F = f)
    (e : W ≅ Z) :
    ∃ F : S.V ≃ₗ[ℂ] T.V, S.Intertwines T F.toLinearMap ∧
      η.comp F.toLinearMap = (Representations.linearMap e.hom).comp ε := by
  let a := Representations.linearMap e.hom
  let b := Representations.linearMap e.inv
  have hba : b.comp a = LinearMap.id := congrArg Representations.linearMap e.hom_inv_id
  have hab : a.comp b = LinearMap.id := congrArg Representations.linearMap e.inv_hom_id
  obtain ⟨F, ⟨hF, hf⟩, _⟩ :=
    hT S (a.comp ε) (pairRestriction_comp_target j r (Representations.morphism_intertwines e.hom) he)
  obtain ⟨G, ⟨hG, hg⟩, _⟩ :=
    hS T (b.comp η) (pairRestriction_comp_target j r (Representations.morphism_intertwines e.inv) hη)
  have hGF : G.comp F = LinearMap.id := by
    obtain ⟨_, _, hu⟩ := hS S ε he
    refine (hu _ ⟨Representations.intertwines_comp hG hF, ?_⟩).trans
      (hu _ ⟨Representations.intertwines_id S, LinearMap.comp_id _⟩).symm
    rw [← LinearMap.comp_assoc, hg, LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc, hba,
      LinearMap.id_comp]
  have hFG : F.comp G = LinearMap.id := by
    obtain ⟨_, _, hu⟩ := hT T η hη
    refine (hu _ ⟨Representations.intertwines_comp hF hG, ?_⟩).trans
      (hu _ ⟨Representations.intertwines_id T, LinearMap.comp_id _⟩).symm
    rw [← LinearMap.comp_assoc, hf, LinearMap.comp_assoc, hg, ← LinearMap.comp_assoc, hab,
      LinearMap.id_comp]
  exact ⟨LinearEquiv.ofLinearMap F G hFG hGF, hF, hf⟩

/-- Compatible character twists commute with relative algebraic
coinduction and preserve the inducing evaluation through the specified
isomorphism of inducing coefficients. -/
theorem equiv_of_twisted_inducing_evaluations
    (j : h →ₗ⁅ℂ⁆ g) (r : A →ₐ[ℂ] B)
    (ζ : PairCharacter P) (ζ₀ : PairCharacter Q)
    (hc : PairCharactersCompatible ζ ζ₀ j r)
    (S T : Representations.{u} P) (W Z : Representations.{u} Q)
    (ε : S.V →ₗ[ℂ] W.V) (η : T.V →ₗ[ℂ] Z.V)
    (he : Representations.IntertwinesRestriction j r.toLinearMap S W ε)
    (hη : Representations.IntertwinesRestriction j r.toLinearMap T Z η)
    (hS : ∀ (X : Representations.{u} P) (f : X.V →ₗ[ℂ] W.V),
      Representations.IntertwinesRestriction j r.toLinearMap X W f →
      ∃! F : X.V →ₗ[ℂ] S.V, X.Intertwines S F ∧ ε.comp F = f)
    (hT : ∀ (X : Representations.{u} P) (f : X.V →ₗ[ℂ] Z.V),
      Representations.IntertwinesRestriction j r.toLinearMap X Z f →
      ∃! F : X.V →ₗ[ℂ] T.V, X.Intertwines T F ∧ η.comp F = f)
    (e : pairCharacterTwist ζ₀ W ≅ Z) :
    ∃ F : S.V ≃ₗ[ℂ] T.V, (pairCharacterTwist ζ S).Intertwines T F.toLinearMap ∧
      η.comp F.toLinearMap = (Representations.linearMap e.hom).comp ε := by
  refine equiv_of_inducing_evaluations j r.toLinearMap (pairCharacterTwist ζ S) T
    (pairCharacterTwist ζ₀ W) Z ε η
    ((pairCharacterTwist_restriction_iff ζ ζ₀ j r hc S W ε).mpr he) hη ?_ hT e
  intro X f hf
  have hf' := (pairCharacterTwist_move_right_restriction ζ ζ₀ j r hc X W f).mp hf
  obtain ⟨F, hF, hu⟩ := hS (pairCharacterTwist (inversePairCharacter ζ) X) f hf'
  refine ⟨F, ⟨(pairCharacterTwist_move_right ζ X S F).mpr hF.1, hF.2⟩, ?_⟩
  intro G hG
  exact hu G ⟨(pairCharacterTwist_move_right ζ X S G).mp hG.1, hG.2⟩

end ClassicalFPP.SectionFour

open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 420000

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

open ClassicalFPP.SectionFour ClassicalFPP.RationalComodule TauCeti.Comodule

universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]

private theorem colinear_of_twisted_map
    (ζ : PairCharacter P) (S T : Representations.{u} P) (hζ : (ζ.value : A) = 1)
    (F : S.V →ₗ[ℂ] T.V) (hf : (pairCharacterTwist ζ S).Intertwines T F) :
    T.coact.comp F = (F.rTensor A).comp S.coact := by
  have hS : (pairCharacterTwist ζ S).coact = S.coact :=
    congrArg (fun c : TauCeti.Comodule ℂ A S.V ↦ c.coact)
      (twist_coaction_of_compact_value_one ζ S hζ)
  have hc : T.coact.comp F = (F.rTensor A).comp (pairCharacterTwist ζ S).coact := hf.2
  exact hc.trans (congrArg (fun d ↦ (F.rTensor A).comp d) hS)

private theorem transfer_twisted_map
    (ζ : PairCharacter P) (S T : Representations.{u} P) {V : Type u}
    [AddCommGroup V] [Module ℂ V] (a : S.V →ₗ[ℂ] V) (b : T.V →ₗ[ℂ] V)
    (ex : ∃ G : S.V ≃ₗ[ℂ] T.V, (pairCharacterTwist ζ S).Intertwines T G.toLinearMap ∧
      T.coact.comp G.toLinearMap = (G.toLinearMap.rTensor A).comp S.coact ∧
      b.comp G.toLinearMap = a)
    (hext : ∀ F G : S.V →ₗ[ℂ] T.V, T.coact.comp F = (F.rTensor A).comp S.coact →
      T.coact.comp G = (G.rTensor A).comp S.coact → b.comp F = b.comp G → F = G)
    (F : S.V →ₗ[ℂ] T.V) (hf : T.coact.comp F = (F.rTensor A).comp S.coact)
    (hε : b.comp F = a) : (pairCharacterTwist ζ S).Intertwines T F := by
  obtain ⟨G, hG, hc, hg⟩ := ex
  exact (hext F G.toLinearMap hf hc (hε.trans hg.symm)).symm ▸ hG

/-- The change of character acts identically on the inducing space.
This formulation uses the universal properties before specializing
the two evaluation maps to the principal series. -/
private theorem equiv_of_twists_at_one
    (j : l →ₗ⁅ℂ⁆ g) (r : A →ₐ[ℂ] B)
    (ζ : PairCharacter P) (ζ₀ χ χ' : PairCharacter L)
    (hc : PairCharactersCompatible ζ ζ₀ j r)
    (hζ : (ζ.value : A) = 1) (hχ : (χ.value : B) = 1) (hχ' : (χ'.value : B) = 1)
    (hd : ∀ x, χ'.differential x = χ.differential x + ζ₀.differential x)
    (S T : Representations.{u} P) (I : Representations.{u} L)
    (ε : S.V →ₗ[ℂ] I.V) (η : T.V →ₗ[ℂ] I.V)
    (he : Representations.IntertwinesRestriction j r.toLinearMap S (pairCharacterTwist χ I) ε)
    (hη : Representations.IntertwinesRestriction j r.toLinearMap T (pairCharacterTwist χ' I) η)
    (hS : ∀ (X : Representations.{u} P) (f : X.V →ₗ[ℂ] I.V),
      Representations.IntertwinesRestriction j r.toLinearMap X (pairCharacterTwist χ I) f →
      ∃! F : X.V →ₗ[ℂ] S.V, X.Intertwines S F ∧ ε.comp F = f)
    (hT : ∀ (X : Representations.{u} P) (f : X.V →ₗ[ℂ] I.V),
      Representations.IntertwinesRestriction j r.toLinearMap X (pairCharacterTwist χ' I) f →
      ∃! F : X.V →ₗ[ℂ] T.V, X.Intertwines T F ∧ η.comp F = f) :
    ∃ F : S.V ≃ₗ[ℂ] T.V,
      (pairCharacterTwist ζ S).Intertwines T F.toLinearMap ∧
      T.coact.comp F.toLinearMap = (F.toLinearMap.rTensor A).comp S.coact ∧
      η.comp F.toLinearMap = ε := by
  have hζ₀ : (ζ₀.value : B) = 1 := by rw [← hc.1, hζ, map_one]
  obtain ⟨e,hid⟩ := trivial_twists_iso I χ χ' ζ₀ hχ hχ' hζ₀ hd
  obtain ⟨F,hF,hε⟩ := equiv_of_twisted_inducing_evaluations j r ζ ζ₀ hc S T
    (pairCharacterTwist χ I) (pairCharacterTwist χ' I) ε η he hη hS hT e
  exact ⟨F,hF,colinear_of_twisted_map ζ S T hζ F.toLinearMap hF,
    hε.trans ((congrArg (fun a : I.V →ₗ[ℂ] I.V ↦ a.comp ε) hid).trans (LinearMap.id_comp ε))⟩

variable (N : NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ χ' : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} L)

local notation "B₀" => N.parabolicData.parabolicPair
local notation "j" => N.parabolicData.parabolic.incl
local notation "r" => N.parabolicData.compact.coordinate.toAlgHom
local notation "I" => N.inflationFunctor.obj Z
local notation "W" => pairCharacterTwist χ (I)
local notation "W'" => pairCharacterTwist χ' (I)
local notation "S" => (N.parameterFunctor χ hP).obj Z
local notation "S'" => (N.parameterFunctor χ' hP).obj Z

/-- An ambient character trivial on the compact group changes the
normalized parameter by its restricted differential. The resulting
isomorphism preserves both the original compact coaction and evaluation
in the inducing coefficient. -/
theorem parameterEvaluation_equiv_of_parameter_shift
    (ζ : PairCharacter P) (ζ₀ : PairCharacter (B₀))
    (hc : PairCharactersCompatible ζ ζ₀ (j) (r))
    (hζ : (ζ.value : A) = 1) (hχ : (χ.value : B) = 1) (hχ' : (χ'.value : B) = 1)
    (hd : ∀ x, χ'.differential x = χ.differential x + ζ₀.differential x) :
    ∃ F : (S).V ≃ₗ[ℂ] (S').V,
      (pairCharacterTwist ζ (S)).Intertwines (S') F.toLinearMap ∧
      (S').coact.comp F.toLinearMap = (F.toLinearMap.rTensor A).comp (S).coact ∧
      (N.parameterEvaluation hP χ' Z).comp F.toLinearMap = N.parameterEvaluation hP χ Z := by
  exact equiv_of_twists_at_one (j) (r) ζ ζ₀ χ χ' hc hζ hχ hχ' hd (S) (S') (I)
    (N.parameterEvaluation hP χ Z) (N.parameterEvaluation hP χ' Z)
    (N.parameterEvaluation_intertwinesRestriction hP χ Z)
    (N.parameterEvaluation_intertwinesRestriction hP χ' Z)
    (N.parameterEvaluation_existsUnique_lift hP χ Z)
    (N.parameterEvaluation_existsUnique_lift hP χ' Z)

/-- Evaluation separates colinear linear maps into the induced module. -/
theorem parameterEvaluation_comp_ext
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    {V : Type u} [AddCommGroup V] [Module ℂ V] (d : TauCeti.Comodule ℂ A V)
    (F G : V →ₗ[ℂ] (S').V)
    (hF : (S').coact.comp F = (F.rTensor A).comp d.coact)
    (hG : (S').coact.comp G = (G.rTensor A).comp d.coact)
    (he : (N.parameterEvaluation hP χ' Z).comp F = (N.parameterEvaluation hP χ' Z).comp G) :
    F = G := by
  letI := d
  letI := (S').coaction
  let f : TauCeti.Comodule.Hom ℂ A V (S').V := ⟨F, hF.symm⟩
  let g : TauCeti.Comodule.Hom ℂ A V (S').V := ⟨G, hG.symm⟩
  have hfg : f = g := by
    apply N.parameterEvaluationCompactHom_injective hP χ' Z hspan d
    letI : TauCeti.Comodule ℂ B V := Corestrict N.parabolicData.compact.coordinate.toCoalgHom
    letI := (W').coaction
    apply TauCeti.Comodule.Hom.ext
    intro v
    exact LinearMap.congr_fun he v
  exact congrArg TauCeti.Comodule.Hom.toLinearMap hfg

/-- The compact identification preserving inducing evaluation carries the
Lie action to its character twist. In particular it preserves the action of
every Lie subalgebra on which the character vanishes. -/
theorem parameterCompactMap_intertwines_of_parameter_shift
    (ζ : PairCharacter P) (ζ₀ : PairCharacter (B₀))
    (hc : PairCharactersCompatible ζ ζ₀ (j) (r))
    (hζ : (ζ.value : A) = 1) (hχ : (χ.value : B) = 1) (hχ' : (χ'.value : B) = 1)
    (hd : ∀ x, χ'.differential x = χ.differential x + ζ₀.differential x)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (F : (S).V →ₗ[ℂ] (S').V)
    (hF : (S').coact.comp F = (F.rTensor A).comp (S).coact)
    (hε : (N.parameterEvaluation hP χ' Z).comp F = N.parameterEvaluation hP χ Z) :
    (pairCharacterTwist ζ (S)).Intertwines (S') F := by
  exact transfer_twisted_map ζ (S) (S') (V := Z.V)
    (N.parameterEvaluation hP χ Z) (N.parameterEvaluation hP χ' Z)
    (N.parameterEvaluation_equiv_of_parameter_shift hP χ χ' Z ζ ζ₀ hc hζ hχ hχ' hd)
    (N.parameterEvaluation_comp_ext hP χ' Z hspan (S).coaction) F hF hε

end ClassicalFPP.OrdinaryInduction.NormalizedData
