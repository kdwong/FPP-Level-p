import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourSplitFlagEvaluation

/-! Transport of the normalized induction along compatible Levi coordinates.
The map is characterized by its composition with evaluation. -/

noncomputable section

open CategoryTheory LieAlgebra TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

set_option Elab.async false
set_option maxHeartbeats 780000
set_option maxRecDepth 3200

/-- Composition of coefficient and evaluation maps along a commutative
square of compact coordinate maps. -/
private theorem splitStage_coaction_comp
    {A₀ A₁ B₀ B₁ V₀ V₁ X : Type}
    [AddCommGroup A₀] [Module ℂ A₀] [AddCommGroup A₁] [Module ℂ A₁]
    [AddCommGroup B₀] [Module ℂ B₀] [AddCommGroup B₁] [Module ℂ B₁]
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup X] [Module ℂ X]
    (r₀ : A₀ →ₗ[ℂ] B₀) (r₁ : A₁ →ₗ[ℂ] B₁)
    (α : A₀ →ₗ[ℂ] A₁) (β : B₀ →ₗ[ℂ] B₁) (hsq : β.comp r₀ = r₁.comp α)
    (ε : X →ₗ[ℂ] V₀) (u : V₀ →ₗ[ℂ] V₁)
    (ρ : X →ₗ[ℂ] X ⊗[ℂ] A₀) (δ₀ : V₀ →ₗ[ℂ] V₀ ⊗[ℂ] B₀) (δ₁ : V₁ →ₗ[ℂ] V₁ ⊗[ℂ] B₁)
    (hε : δ₀.comp ε = (TensorProduct.map ε r₀).comp ρ)
    (hu : δ₁.comp u = (TensorProduct.map u β).comp δ₀) :
    δ₁.comp (u.comp ε) = (TensorProduct.map (u.comp ε) r₁).comp
      ((TensorProduct.map LinearMap.id α).comp ρ) := by
  apply LinearMap.ext
  intro x
  have hu' := LinearMap.congr_fun hu (ε x)
  have hε' := LinearMap.congr_fun hε x
  simp only [LinearMap.comp_apply] at hu' hε' ⊢
  rw [hu', hε', TensorProduct.map_map, TensorProduct.map_map, LinearMap.comp_id, hsq]

private theorem splitStage_coaction_inverse
    {B₀ B₁ V₀ V₁ : Type}
    [AddCommGroup B₀] [Module ℂ B₀] [AddCommGroup B₁] [Module ℂ B₁]
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
    (e : V₀ ≃ₗ[ℂ] V₁) (α : B₀ →ₗ[ℂ] B₁) (β : B₁ →ₗ[ℂ] B₀)
    (hβα : β.comp α = LinearMap.id)
    (δ₀ : V₀ →ₗ[ℂ] V₀ ⊗[ℂ] B₀) (δ₁ : V₁ →ₗ[ℂ] V₁ ⊗[ℂ] B₁)
    (he : δ₁.comp e.toLinearMap = (TensorProduct.map e.toLinearMap α).comp δ₀) :
    δ₀.comp e.symm.toLinearMap = (TensorProduct.map e.symm.toLinearMap β).comp δ₁ := by
  have hi : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
    LinearMap.ext e.symm_apply_apply
  apply LinearMap.ext
  intro v
  have h := LinearMap.congr_fun he (e.symm v)
  change δ₁ (e (e.symm v)) = TensorProduct.map e.toLinearMap α (δ₀ (e.symm v)) at h
  rw [e.apply_symm_apply] at h
  change δ₀ (e.symm v) = TensorProduct.map e.symm.toLinearMap β (δ₁ v)
  rw [h, TensorProduct.map_map, hi, hβα, TensorProduct.map_id, LinearMap.id_apply]

/-- The two lifts are mutually inverse as soon as their evaluations
compose to the original evaluation. -/
private theorem splitStage_lift_comp_id
    {A₀ B₀ g₀ l₀ V : Type}
    [CommRing A₀] [HopfAlgebra ℂ A₀] [CommRing B₀] [HopfAlgebra ℂ B₀]
    [LieRing g₀] [LieAlgebra ℂ g₀] [LieRing l₀] [LieAlgebra ℂ l₀]
    [AddCommGroup V] [Module ℂ V]
    {P₀ : GKCoordinates A₀ g₀} [P₀.Presentation] {L₀ : GKCoordinates B₀ l₀} [L₀.Presentation]
    (N₀ : OrdinaryInduction.NormalizedData P₀ L₀)
    (hP : EnvelopingCoaction.PreservesBracket P₀.adjoint)
    (χ : PairCharacter N₀.parabolicData.parabolicPair) (Z₀ : Representations.{0} L₀)
    (Y : Representations.{0} P₀) (u : Z₀.V ≃ₗ[ℂ] V) (η : Y.V →ₗ[ℂ] V) :
    let X := (N₀.parameterFunctor χ hP).obj Z₀
    let ε := N₀.parameterEvaluation hP χ Z₀
    ∀ (j : X.V →ₗ[ℂ] Y.V) (k : Y.V →ₗ[ℂ] X.V), X.Intertwines Y j → Y.Intertwines X k →
      η.comp j = u.toLinearMap.comp ε → ε.comp k = u.symm.toLinearMap.comp η →
      k.comp j = LinearMap.id := by
  intro X ε j k hj hk hje hke
  have he : ε.comp (k.comp j) = ε := by
    have hi : u.symm.toLinearMap.comp u.toLinearMap = LinearMap.id :=
      LinearMap.ext u.symm_apply_apply
    rw [← LinearMap.comp_assoc, hke, LinearMap.comp_assoc, hje, ← LinearMap.comp_assoc,
      hi, LinearMap.id_comp]
  have hm := N₀.parameterEvaluation_existsUnique_lift hP χ Z₀ X ε
    (N₀.parameterEvaluation_intertwinesRestriction hP χ Z₀)
  exact hm.unique ⟨Representations.intertwines_comp hk hj, he⟩
    ⟨Representations.intertwines_id X, LinearMap.comp_id _⟩

section

variable {A₀ g₀ U₀ : Type} [CommRing A₀] [HopfAlgebra ℂ A₀]
  [LieRing g₀] [LieAlgebra ℂ g₀] [AddCommGroup U₀] [Module ℂ U₀]
  {P₀ : GKCoordinates A₀ g₀} [P₀.Presentation] (X Y : Representations.{0} P₀)
  (η : Y.V →ₗ[ℂ] U₀) (ψ : X.V →ₗ[ℂ] U₀)

private theorem splitStage_morphism_of_lift
    (hl : ∃ f : X.V →ₗ[ℂ] Y.V, X.Intertwines Y f ∧ η.comp f = ψ) :
    ∃ j : X ⟶ Y, η.comp (Representations.linearMap j) = ψ := by
  obtain ⟨f, hf, he⟩ := hl
  exact ⟨Representations.ofMap f hf, he⟩

private theorem splitStage_iso_of_lift
    (j : X ⟶ Y) (k : Y.V →ₗ[ℂ] X.V)
    (he : η.comp (Representations.linearMap j) = ψ)
    (hjk : (Representations.linearMap j).comp k = LinearMap.id)
    (hkj : k.comp (Representations.linearMap j) = LinearMap.id) :
    ∃ e : X ≅ Y, η.comp (Representations.linearMap e.hom) = ψ :=
  ⟨Representations.isoOfLinearEquiv (LinearEquiv.ofLinearMap (Representations.linearMap j) k hjk hkj)
    (Representations.morphism_intertwines j), he⟩

end


open private associatedLeviTransport_generic associatedLevi_coaction_generic
  associatedLevi_inverse_generic associatedLeviFibre_generic from
  ClassicalFPP.SectionFourLemma47AssociatedParabolics

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

section Complexified

variable {A₀ B₀ C₀ : CommHopfAlgCat.{0} ℝ}
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "B" => ℂ ⊗[ℝ] B₀
local notation "C" => ℂ ⊗[ℝ] C₀


private theorem associatedInductionLift {g : Type}
    [LieRing g] [LieAlgebra ℂ g] (P : GKCoordinates A g) [P.Presentation]
    (L L' : LieSubalgebra ℂ g) (Q : GKCoordinates B L) [Q.Presentation] (Q' : GKCoordinates C L') [Q'.Presentation]
    (r : A →ₐc[ℂ] B) (r' : A →ₐc[ℂ] C) (e : B ≃ₐc[ℂ] C)
    (he : e.toBialgHom.comp r = r')
    (j : L' →ₗ⁅ℂ⁆ L) (hj : L.incl.comp j = L'.incl)
    (hQ : L.incl.comp Q.inclusion = (coordinateRestrictedPair P r).inclusion)
    (hQ' : L'.incl.comp Q'.inclusion = (coordinateRestrictedPair P r').inclusion)
    (hAdj : (L.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
      (coordinateRestrictedPair P r).adjoint.coact.comp L.incl.toLinearMap)
    (hAdj' : (L'.incl.toLinearMap.rTensor C).comp Q'.adjoint.coact =
      (coordinateRestrictedPair P r').adjoint.coact.comp L'.incl.toLinearMap)
    {D E l l' : Type} [CommRing D] [HopfAlgebra ℂ D] [CommRing E] [HopfAlgebra ℂ E]
    [LieRing l] [LieAlgebra ℂ l] [LieRing l'] [LieAlgebra ℂ l']
    {R : GKCoordinates D l} [R.Presentation] {R' : GKCoordinates E l'} [R'.Presentation]
    (N : OrdinaryInduction.NormalizedData Q R)
    (N' : OrdinaryInduction.NormalizedData Q' R')
    (h : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (h' : EnvelopingCoaction.PreservesBracket Q'.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair)
    (χ' : PairCharacter N'.parabolicData.parabolicPair)
    (Z : Representations.{0} R) (Z' : Representations.{0} R')
    (U : Z.V ≃ₗ[ℂ] Z'.V)
    (p : N'.parabolicData.parabolic ≃ₗ⁅ℂ⁆ N.parabolicData.parabolic)
    (hp : ∀ y, (p y).val = j y.val)
    (hact : ∀ y v, U ((pairCharacterTwist χ (N.inflationFunctor.obj Z)).action (p y) v) =
      (pairCharacterTwist χ' (N'.inflationFunctor.obj Z')).action y (U v))
    (β : D →ₗ[ℂ] E)
    (hsq : β.comp N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap =
      N'.parabolicData.compact.coordinate.toCoalgHom.toLinearMap.comp
        e.toBialgHom.toCoalgHom.toLinearMap)
    (hco : (pairCharacterTwist χ' (N'.inflationFunctor.obj Z')).coact.comp U.toLinearMap =
      (TensorProduct.map U.toLinearMap β).comp (pairCharacterTwist χ (N.inflationFunctor.obj Z)).coact) :
    ∃ lift : ((associatedLeviTransport_generic (A₀ := A₀) (B₀ := B₀) (C₀ := C₀)
      P L L' Q Q' r r' e.toBialgHom he j hj hQ hQ' hAdj hAdj').obj ((N.parameterFunctor χ h).obj Z)) ⟶ (N'.parameterFunctor χ' h').obj Z',
      (N'.parameterEvaluation h' χ' Z').comp (Representations.linearMap lift) =
        U.toLinearMap.comp (N.parameterEvaluation h χ Z) := by
  let X := (N.parameterFunctor χ h).obj Z
  let Y := (N'.parameterFunctor χ' h').obj Z'
  let W := pairCharacterTwist χ (N.inflationFunctor.obj Z)
  let W' := pairCharacterTwist χ' (N'.inflationFunctor.obj Z')
  let ε := N.parameterEvaluation h χ Z
  let r₀ := N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
  let r₁ := N'.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
  let α := e.toBialgHom.toCoalgHom.toLinearMap
  let T := associatedLeviTransport_generic (A₀ := A₀) (B₀ := B₀) (C₀ := C₀)
    P L L' Q Q' r r' e.toBialgHom he j hj hQ hQ' hAdj hAdj'
  have hev := N.parameterEvaluation_intertwinesRestriction h χ Z
  have hec := splitStage_coaction_comp r₀ r₁ α β hsq ε U.toLinearMap
    X.coact W.coact W'.coact hev.2 hco
  have hT : (T.obj X).coact = (TensorProduct.map LinearMap.id α).comp X.coact := by
    have heq := associatedLevi_coaction_generic (A₀ := A₀) (B₀ := B₀) (C₀ := C₀)
      P L L' Q Q' r r' e.toBialgHom he j hj hQ hQ' hAdj hAdj' X
    exact congrArg (fun t : TauCeti.Comodule ℂ C X.V ↦ t.coact) heq
  have hres : Representations.IntertwinesRestriction
      N'.parabolicData.parabolic.incl r₁ (T.obj X) W' (U.toLinearMap.comp ε) := by
    refine ⟨fun y v ↦ ?_, hec.trans ?_⟩
    · have ha : X.action (j y.val) v = X.action (p y).val v :=
        congrArg (fun a ↦ X.action a v) (hp y).symm
      exact (congrArg (fun z ↦ U (ε z)) ha).trans
        ((congrArg U (hev.1 (p y) v)).trans (hact y (ε v)))
    exact congrArg (TensorProduct.map (U.toLinearMap.comp ε) r₁).comp hT.symm
  exact splitStage_morphism_of_lift (T.obj X) Y (N'.parameterEvaluation h' χ' Z')
    (U.toLinearMap.comp ε) (N'.parameterEvaluation_exists_lift h' χ' Z' _ _ hres)

set_option maxHeartbeats 1400000 in
/-- An identification of the normalized fibres compatible with the parabolic
actions and the two compact restrictions induces an isomorphism preserving
evaluation under the canonical identification of the underlying spaces. -/
theorem associatedInductionIso {g : Type}
    [LieRing g] [LieAlgebra ℂ g] (P : GKCoordinates A g) [P.Presentation]
    (L L' : LieSubalgebra ℂ g) (Q : GKCoordinates B L) [Q.Presentation] (Q' : GKCoordinates C L') [Q'.Presentation]
    (r : A →ₐc[ℂ] B) (r' : A →ₐc[ℂ] C) (e : B ≃ₐc[ℂ] C)
    (he : e.toBialgHom.comp r = r') (he' : e.symm.toBialgHom.comp r' = r)
    (j : L' →ₗ⁅ℂ⁆ L) (hj : L.incl.comp j = L'.incl)
    (k : L →ₗ⁅ℂ⁆ L') (hk : L'.incl.comp k = L.incl)
    (hQ : L.incl.comp Q.inclusion = (coordinateRestrictedPair P r).inclusion)
    (hQ' : L'.incl.comp Q'.inclusion = (coordinateRestrictedPair P r').inclusion)
    (hAdj : (L.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
      (coordinateRestrictedPair P r).adjoint.coact.comp L.incl.toLinearMap)
    (hAdj' : (L'.incl.toLinearMap.rTensor C).comp Q'.adjoint.coact =
      (coordinateRestrictedPair P r').adjoint.coact.comp L'.incl.toLinearMap)
    {D E l l' : Type} [CommRing D] [HopfAlgebra ℂ D] [CommRing E] [HopfAlgebra ℂ E]
    [LieRing l] [LieAlgebra ℂ l] [LieRing l'] [LieAlgebra ℂ l']
    {R : GKCoordinates D l} [R.Presentation] {R' : GKCoordinates E l'} [R'.Presentation]
    (N : OrdinaryInduction.NormalizedData Q R)
    (N' : OrdinaryInduction.NormalizedData Q' R')
    (h : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (h' : EnvelopingCoaction.PreservesBracket Q'.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair)
    (χ' : PairCharacter N'.parabolicData.parabolicPair)
    (Z : Representations.{0} R) (Z' : Representations.{0} R')
    (U : Z.V ≃ₗ[ℂ] Z'.V)
    (p : N'.parabolicData.parabolic ≃ₗ⁅ℂ⁆ N.parabolicData.parabolic)
    (hp : ∀ y, (p y).val = j y.val)
    (hact : ∀ y v, U ((pairCharacterTwist χ (N.inflationFunctor.obj Z)).action (p y) v) =
      (pairCharacterTwist χ' (N'.inflationFunctor.obj Z')).action y (U v))
    (β : D →ₗ[ℂ] E)
    (hsq : β.comp N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap =
      N'.parabolicData.compact.coordinate.toCoalgHom.toLinearMap.comp
        e.toBialgHom.toCoalgHom.toLinearMap)
    (hco : (pairCharacterTwist χ' (N'.inflationFunctor.obj Z')).coact.comp U.toLinearMap =
      (TensorProduct.map U.toLinearMap β).comp (pairCharacterTwist χ (N.inflationFunctor.obj Z)).coact)
    (β' : E →ₗ[ℂ] D) (hβ : β'.comp β = LinearMap.id)
    (hsq' : β'.comp N'.parabolicData.compact.coordinate.toCoalgHom.toLinearMap =
      N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap.comp
        e.symm.toBialgHom.toCoalgHom.toLinearMap) :
    ∃ iso : ((associatedLeviTransport_generic (A₀ := A₀) (B₀ := B₀) (C₀ := C₀)
      P L L' Q Q' r r' e.toBialgHom he j hj hQ hQ' hAdj hAdj').obj ((N.parameterFunctor χ h).obj Z)) ≅ (N'.parameterFunctor χ' h').obj Z',
      (N'.parameterEvaluation h' χ' Z').comp (Representations.linearMap iso.hom) =
        (U.toLinearMap.comp (N.parameterEvaluation h χ Z)).comp
          (associatedLeviFibre_generic (A₀ := A₀) (B₀ := B₀) (C₀ := C₀)
            P L L' Q Q' r r' e.toBialgHom he j hj hQ hQ' hAdj hAdj'
            ((N.parameterFunctor χ h).obj Z)).toLinearMap := by
  let X := (N.parameterFunctor χ h).obj Z
  let Y := (N'.parameterFunctor χ' h').obj Z'
  let T := associatedLeviTransport_generic (A₀ := A₀) (B₀ := B₀) (C₀ := C₀)
    P L L' Q Q' r r' e.toBialgHom he j hj hQ hQ' hAdj hAdj'
  let T' := associatedLeviTransport_generic (A₀ := A₀) (B₀ := C₀) (C₀ := B₀)
    P L' L Q' Q r' r e.symm.toBialgHom he' k hk hQ' hQ hAdj' hAdj
  have hp' (x : N.parabolicData.parabolic) : (p.symm x).val = k x.val := by
    apply Subtype.ext
    have hx : j (p.symm x).val = x.val :=
      (hp (p.symm x)).symm.trans (congrArg Subtype.val (p.apply_symm_apply x))
    exact ((LieHom.congr_fun hj _).symm.trans (congrArg L.incl hx)).trans
      (LieHom.congr_fun hk x.val).symm
  have ha' (x : N.parabolicData.parabolic) (v : Z'.V) :
      U.symm ((pairCharacterTwist χ' (N'.inflationFunctor.obj Z')).action (p.symm x) v) =
        (pairCharacterTwist χ (N.inflationFunctor.obj Z)).action x (U.symm v) := by
    apply U.injective
    have heq := hact (p.symm x) (U.symm v)
    rw [p.apply_symm_apply, U.apply_symm_apply] at heq
    exact (U.apply_symm_apply _).trans heq.symm
  have hco' := splitStage_coaction_inverse U β β' hβ
    (pairCharacterTwist χ (N.inflationFunctor.obj Z)).coact
    (pairCharacterTwist χ' (N'.inflationFunctor.obj Z')).coact hco
  refine (associatedInductionLift (A₀ := A₀) (B₀ := B₀) (C₀ := C₀)
    P L L' Q Q' r r' e he j hj hQ hQ' hAdj hAdj' N N' h h' χ χ' Z Z' U p hp hact β hsq hco).elim
      fun f hf ↦ ?_
  refine (associatedInductionLift (A₀ := A₀) (B₀ := C₀) (C₀ := B₀)
    P L' L Q' Q r' r e.symm he' k hk hQ' hQ hAdj' hAdj N' N h' h χ' χ Z' Z U.symm p.symm hp'
    ha' β' hsq' hco').elim fun b hb ↦ ?_
  let i := Representations.linearMap f
  let i' := Representations.linearMap b
  have hi := Representations.morphism_intertwines f
  have hi' := Representations.morphism_intertwines b
  have gi := associatedLevi_inverse_generic (A₀ := A₀) (B₀ := B₀) (C₀ := C₀)
    P L L' Q Q' r r' e he he' j hj k hk hQ hQ' hAdj hAdj' X Y i hi
  have gi' := associatedLevi_inverse_generic (A₀ := A₀) (B₀ := C₀) (C₀ := B₀)
    P L' L Q' Q r' r e.symm he' he k hk j hj hQ' hQ hAdj' hAdj Y X i' hi'
  have hbi := splitStage_lift_comp_id N h χ Z (T'.obj Y) U
    (N'.parameterEvaluation h' χ' Z') i i' gi hi' hf hb
  have hib := splitStage_lift_comp_id N' h' χ' Z' (T.obj X) U.symm
    (N.parameterEvaluation h χ Z) i' i gi' hi hb hf
  exact splitStage_iso_of_lift (T.obj X) Y (N'.parameterEvaluation h' χ' Z')
    (U.toLinearMap.comp (N.parameterEvaluation h χ Z)) f i' hf hib hbi

end Complexified
end ClassicalFPP.SectionFour
