import ClassicalFPP.OrdinaryOppositeTransport

noncomputable section

set_option quotPrecheck false

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

namespace ClassicalFPP.Representations

variable {A B B' g d d' : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [CommRing B'] [HopfAlgebra ℂ B']
    [LieRing g] [LieAlgebra ℂ g] [LieRing d] [LieAlgebra ℂ d] [LieRing d'] [LieAlgebra ℂ d']
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B d} [L.Presentation] {L' : GKCoordinates B' d'} [L'.Presentation]

/-- Conjugation of parabolic evaluation with the compact coordinate
algebra transported by the specified map. -/
theorem intertwinesRestriction_translate_along
    (hA : AlgebraicPointsSeparate A) (k : WithConv (A →ₐ[ℂ] ℂ))
    (hk : ∀ q, k * q = q * k)
    {j : d →ₗ⁅ℂ⁆ g} {j' : d' →ₗ⁅ℂ⁆ g} {r : A →ₗ[ℂ] B} {r' : A →ₗ[ℂ] B'}
    (q : B →ₗ[ℂ] B') (hr : q.comp r = r')
    (p : d' →ₗ⁅ℂ⁆ d) (hp : ∀ x, atPoint k.ofConv P.adjoint (j' x) = j (p x))
    {X : Representations P} {W : Representations L} {W' : Representations L'}
    (U : W.V →ₗ[ℂ] W'.V)
    (hU : ∀ x w, U (W.action (p x) w) = W'.action x (U w))
    (hUc : W'.coact.comp U = (TensorProduct.map U q).comp W.coact)
    {f : X.V →ₗ[ℂ] W.V} (hf : IntertwinesRestriction j r X W f) :
    IntertwinesRestriction j' r' X W' (U.comp (f.comp (atPoint k.ofConv X.coaction))) := by
  let ρ := atPoint k.ofConv X.coaction
  refine ⟨fun x v ↦ ?_, ?_⟩
  · change U (f (ρ (X.action (j' x) v))) = W'.action x (U (f (ρ v)))
    rw [(X.atPoint_action k.ofConv (j' x) v), hp, hf.1, hU]
  · have hc : X.coact.comp ρ = (TensorProduct.map ρ LinearMap.id).comp X.coact :=
      (centralPoint_colinear hA k hk X.coaction).symm
    apply LinearMap.ext
    intro v
    have h₁ := LinearMap.congr_fun hUc (f (ρ v))
    have h₂ := LinearMap.congr_fun hf.2 (ρ v)
    have h₃ := LinearMap.congr_fun hc v
    change W'.coact (U (f (ρ v))) = TensorProduct.map U q (W.coact (f (ρ v))) at h₁
    change W.coact (f (ρ v)) = TensorProduct.map f r (X.coact (ρ v)) at h₂
    change X.coact (ρ v) = TensorProduct.map ρ LinearMap.id (X.coact v) at h₃
    change W'.coact (U (f (ρ v))) = TensorProduct.map (U.comp (f.comp ρ)) r' (X.coact v)
    rw [h₁, h₂, h₃]
    simp only [TensorProduct.map_map, LinearMap.comp_id, LinearMap.comp_assoc, hr]

private theorem endomorphism_eq_id_of_unique
    (X : Representations.{0} P) {W : Type} [AddCommGroup W] [Module ℂ W]
    (ev : X.V →ₗ[ℂ] W) {f : X.V →ₗ[ℂ] X.V}
    (h : ∀ g : X.V →ₗ[ℂ] X.V, X.Intertwines X g ∧ ev.comp g = ev → g = f)
    (u : X ⟶ X) (hu : ev.comp (linearMap u) = ev) : u = 𝟙 X :=
  hom_ext ((h _ ⟨morphism_intertwines u,hu⟩).trans
    (h _ ⟨intertwines_id X,LinearMap.comp_id ev⟩).symm)

end ClassicalFPP.Representations

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

open Representations ClassicalFPP.SectionFour

variable {A B B' g l l' : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [CommRing B'] [HopfAlgebra ℂ B']
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l] [LieRing l'] [LieAlgebra ℂ l']
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation] {L' : GKCoordinates B' l'} [L'.Presentation]
    (N : NormalizedData P L) (N' : NormalizedData P L')
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations L)
    (χ' : PairCharacter N'.parabolicData.parabolicPair) (Z' : Representations L')

local notation "D" => N.parabolicData.parabolic
local notation "D'" => N'.parabolicData.parabolic
local notation "S" => ((N.parameterFunctor χ hP).obj Z)
local notation "S'" => ((N'.parameterFunctor χ' hP).obj Z')
local notation "W" => pairCharacterTwist χ (N.inflationFunctor.obj Z)
local notation "W'" => pairCharacterTwist χ' (N'.inflationFunctor.obj Z')
local notation "ev" => N.parameterEvaluation hP χ Z
local notation "ev'" => N'.parameterEvaluation hP χ' Z'
local notation "r" => N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
local notation "r'" => N'.parabolicData.compact.coordinate.toCoalgHom.toLinearMap

/-- The normalized evaluation identifies conjugate ordinary standard
modules when the two compact coordinate algebras are isomorphic. -/
theorem exists_parameterIso_of_associated_central_conjugacy
    (hA : AlgebraicPointsSeparate A) (k : WithConv (A →ₐ[ℂ] ℂ))
    (hk : ∀ q, k * q = q * k) (Q : B ≃ₗ[ℂ] B') (hr : Q.toLinearMap.comp r = r')
    (p : D' ≃ₗ⁅ℂ⁆ D) (hp : ∀ x, atPoint k.ofConv P.adjoint x.val = (p x).val)
    (U : (W).V ≃ₗ[ℂ] (W').V)
    (hU : ∀ x w, U ((W).action (p x) w) = (W').action x (U w))
    (hUc : (W').coact.comp U.toLinearMap = (TensorProduct.map U.toLinearMap Q.toLinearMap).comp (W).coact) :
    ∃ E : S ≅ S', (ev').comp (linearMap E.hom) =
      U.toLinearMap.comp ((ev).comp (atPoint k.ofConv (S).coaction)) := by
  have hk' (q : WithConv (A →ₐ[ℂ] ℂ)) : k⁻¹ * q = q * k⁻¹ :=
    (show Commute k q from hk q).inv_left.eq
  have hp' (x : D) : atPoint k⁻¹.ofConv P.adjoint x.val = (p.symm x).val := by
    calc
      _ = atPoint k⁻¹.ofConv P.adjoint (p (p.symm x)).val := by rw [p.apply_symm_apply]
      _ = _ := by rw [← hp (p.symm x), ← atPoint_convMul, inv_mul_cancel, atPoint_convOne]
  have hr' : Q.symm.toLinearMap.comp r' = r := by
    ext v
    rw [← hr]
    exact Q.symm_apply_apply (r v)
  have hU' (x : D) (w : (W').V) : U.symm ((W').action (p.symm x) w) = (W).action x (U.symm w) := by
    apply U.injective
    simpa only [U.apply_symm_apply, p.apply_symm_apply] using
      (hU (p.symm x) (U.symm w)).symm
  have hUc' : (W).coact.comp U.symm.toLinearMap =
      (TensorProduct.map U.symm.toLinearMap Q.symm.toLinearMap).comp (W').coact := by
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := U.surjective w
    have h := DFunLike.congr_fun hUc v
    change (W').coact (U v) = TensorProduct.map U.toLinearMap Q.toLinearMap ((W).coact v) at h
    change (W).coact (U.symm (U v)) =
      TensorProduct.map U.symm.toLinearMap Q.symm.toLinearMap ((W').coact (U v))
    rw [U.symm_apply_apply, h, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
    rw [show U.symm.toLinearMap.comp U.toLinearMap = LinearMap.id from
      LinearMap.ext U.symm_apply_apply,
      show Q.symm.toLinearMap.comp Q.toLinearMap = LinearMap.id from
      LinearMap.ext Q.symm_apply_apply]
    rw [TensorProduct.map_id, LinearMap.id_apply]
  have he := N.parameterEvaluation_intertwinesRestriction hP χ Z
  have he' := N'.parameterEvaluation_intertwinesRestriction hP χ' Z'
  have hf := intertwinesRestriction_translate_along hA k hk
    (j' := N'.parabolicData.parabolic.incl) Q.toLinearMap hr
    p.toLieHom hp U.toLinearMap hU hUc he
  have hg := intertwinesRestriction_translate_along hA k⁻¹ hk'
    (j' := N.parabolicData.parabolic.incl) Q.symm.toLinearMap hr'
    p.symm.toLieHom hp' U.symm.toLinearMap hU' hUc' he'
  obtain ⟨f, ⟨hf₁, hf₂⟩, _⟩ := N'.parameterEvaluation_existsUnique_lift hP χ' Z' S _ hf
  obtain ⟨g, ⟨hg₁, hg₂⟩, _⟩ := N.parameterEvaluation_existsUnique_lift hP χ Z S' _ hg
  let F : S ⟶ S' := ofMap f hf₁
  let G : S' ⟶ S := ofMap g hg₁
  obtain ⟨_, _, uniq⟩ := N.parameterEvaluation_existsUnique_lift hP χ Z S ev he
  obtain ⟨_, _, uniq'⟩ := N'.parameterEvaluation_existsUnique_lift hP χ' Z' S' ev' he'
  have hFG := comp_evaluation_of_inverse_translations k U F G ev ev' hf₂ hg₂
  have hGF := comp_evaluation_of_inverse_translations k⁻¹ U.symm G F ev' ev hg₂
    (by rw [inv_inv, LinearEquiv.symm_symm]; exact hf₂)
  refine ⟨⟨F, G, ?_, ?_⟩, hf₂⟩
  · exact endomorphism_eq_id_of_unique (S) ev uniq (F ≫ G) hFG
  · exact endomorphism_eq_id_of_unique (S') ev' uniq' (G ≫ F) hGF

end ClassicalFPP.OrdinaryInduction.NormalizedData
