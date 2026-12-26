import ClassicalFPP.AdjointPairAction
import ClassicalFPP.FixedEnvelopingLieRestriction
import ClassicalFPP.InvariantEnvelopingMultiplicity

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.GKModule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

section Restriction

variable {A h g : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing h] [LieAlgebra ℂ h] [LieRing g] [LieAlgebra ℂ g]
  {P : PairCoordinates A g} {K : PairCoordinates A h}

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "ρ" X => UniversalEnvelopingAlgebra.lift ℂ (GKModule.action X)

/-- Evaluation of a compact coefficient of enveloping operators on an
ambient joint module after restriction to the compact Lie algebra. -/
def envelopingActionAlong
    (j : h →ₗ⁅ℂ⁆ g) (hj : j.comp K.inclusion = P.inclusion)
    (ha : (j.toLinearMap.rTensor A).comp K.adjoint.coact = P.adjoint.coact.comp j.toLinearMap)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hA : AlgebraicPointsSeparate A) (E : GKModule.{u} K) (e : E.V →ₗ[ℂ] U)
    (he : ∀ y t, e (E.action y t) = (ι (j y) : U) * e t - e t * ι (j y))
    (hp : ∀ (p : A →ₐ[ℂ] ℂ) (t : E.V), e (atPoint p E.coaction t) =
      atPoint p (EnvelopingCoaction.comodule P.adjoint hP) (e t))
    (X : GKModule.{u} P) :
    let R := restrictLieFunctor j hj ha
    tensorProduct (R.obj X) E hA ⟶ R.obj X := by
  let R := restrictLieFunctor j hj ha
  let L : X.V ⊗[ℂ] E.V →ₗ[ℂ] X.V :=
    TensorProduct.lift (LinearMap.flip ((ρ X).toLinearMap.comp e))
  have hL (v : X.V) (t : E.V) : L (v ⊗ₜ[ℂ] t) = (ρ X) (e t) v := rfl
  refine ofMap L ⟨?_, ?_⟩
  · intro y z
    have h : L.comp ((tensorProduct (R.obj X) E hA).action y) =
        ((R.obj X).action y).comp L := by
      apply TensorProduct.ext'
      intro v t
      let v₀ : X.V := v
      change L ((tensorProduct (R.obj X) E hA).action y (v₀ ⊗ₜ[ℂ] t)) =
        X.action (j y) (L (v₀ ⊗ₜ[ℂ] t))
      rw [tensorProduct_action_tmul]
      change L (X.action (j y) v₀ ⊗ₜ[ℂ] t + v₀ ⊗ₜ[ℂ] E.action y t) =
        X.action (j y) (L (v₀ ⊗ₜ[ℂ] t))
      rw [map_add L]
      change (ρ X) (e t) (X.action (j y) v₀) + (ρ X) (e (E.action y t)) v₀ =
        X.action (j y) ((ρ X) (e t) v₀)
      rw [he, map_sub, map_mul, map_mul,
        UniversalEnvelopingAlgebra.lift_ι_apply]
      change (ρ X) (e t) (X.action (j y) v₀) +
        (X.action (j y) ((ρ X) (e t) v₀) - (ρ X) (e t) (X.action (j y) v₀)) = _
      abel
    exact LinearMap.congr_fun h z
  · symm
    apply colinear_of_algebraicPoints hA
    intro p z
    have h : L.comp (atPoint p (tensorProduct (R.obj X) E hA).coaction) =
        (atPoint p X.coaction).comp L := by
      apply TensorProduct.ext'
      intro v t
      let _ := X.coaction
      let _ := E.coaction
      change L (atPoint p (tensor ℂ A X.V E.V) (v ⊗ₜ[ℂ] t)) =
        atPoint p X.coaction (L (v ⊗ₜ[ℂ] t))
      rw [atPoint_tensor, hL, hL, hp]
      exact (atPoint_envelopingAction X hP p (e t) v).symm
    exact LinearMap.congr_fun h z

@[simp] theorem envelopingActionAlong_apply
    (j : h →ₗ⁅ℂ⁆ g) (hj : j.comp K.inclusion = P.inclusion)
    (ha : (j.toLinearMap.rTensor A).comp K.adjoint.coact = P.adjoint.coact.comp j.toLinearMap)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hA : AlgebraicPointsSeparate A) (E : GKModule.{u} K) (e : E.V →ₗ[ℂ] U)
    (he : ∀ y t, e (E.action y t) = (ι (j y) : U) * e t - e t * ι (j y))
    (hp : ∀ (p : A →ₐ[ℂ] ℂ) (t : E.V), e (atPoint p E.coaction t) =
      atPoint p (EnvelopingCoaction.comodule P.adjoint hP) (e t))
    (X : GKModule.{u} P) (v : X.V) (t : E.V) :
    linearMap (envelopingActionAlong j hj ha hP hA E e he hp X) (v ⊗ₜ[ℂ] t) =
      (ρ X) (e t) v := rfl

/-- Compact evaluation of enveloping operators is natural in the ambient
joint module. -/
def envelopingActionAlongNatTrans
    (j : h →ₗ⁅ℂ⁆ g) (hj : j.comp K.inclusion = P.inclusion)
    (ha : (j.toLinearMap.rTensor A).comp K.adjoint.coact = P.adjoint.coact.comp j.toLinearMap)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hA : AlgebraicPointsSeparate A) (E : GKModule.{u} K) (e : E.V →ₗ[ℂ] U)
    (he : ∀ y t, e (E.action y t) = (ι (j y) : U) * e t - e t * ι (j y))
    (hp : ∀ (p : A →ₐ[ℂ] ℂ) (t : E.V), e (atPoint p E.coaction t) =
      atPoint p (EnvelopingCoaction.comodule P.adjoint hP) (e t))
    :
    restrictLieFunctor j hj ha ⋙ tensorRight E hA ⟶ restrictLieFunctor j hj ha where
  app := envelopingActionAlong j hj ha hP hA E e he hp
  naturality {X Y} f := by
    apply hom_ext
    apply TensorProduct.ext'
    intro v t
    change (ρ Y) (e t) (linearMap f v) = linearMap f ((ρ X) (e t) v)
    exact (enveloping_action_natural (linearMap f) (morphism_intertwines f).1 (e t) v).symm



end Restriction

section SamePair

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : PairCoordinates A g}

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "ρ" X => UniversalEnvelopingAlgebra.lift ℂ (GKModule.action X)

private def envelopingEvaluationMap
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hA : AlgebraicPointsSeparate A) (E : GKModule.{u} P) (e : E.V →ₗ[ℂ] U)
    (he : ∀ y t, e (E.action y t) = (ι y : U) * e t - e t * ι y)
    (hp : ∀ (p : A →ₐ[ℂ] ℂ) (t : E.V), e (atPoint p E.coaction t) =
      atPoint p (EnvelopingCoaction.comodule P.adjoint hP) (e t))
    (X : GKModule.{u} P) :
    tensorProduct X E hA ⟶ X := by
  let j : g →ₗ⁅ℂ⁆ g := LieHom.id
  have hj : j.comp P.inclusion = P.inclusion := by ext; rfl
  have ha : (j.toLinearMap.rTensor A).comp P.adjoint.coact =
      P.adjoint.coact.comp j.toLinearMap := by
    change (LinearMap.id : g →ₗ[ℂ] g).rTensor A ∘ₗ P.adjoint.coact =
      P.adjoint.coact ∘ₗ (LinearMap.id : g →ₗ[ℂ] g)
    rw [LinearMap.rTensor_id, LinearMap.id_comp, LinearMap.comp_id]
  let X₀ := (restrictLieFunctor j hj ha).obj X
  let a : tensorProduct X₀ E hA ⟶ X₀ :=
    envelopingActionAlong (P := P) (K := P) j hj ha hP hA E e he hp X
  let L : (tensorProduct X E hA).V →ₗ[ℂ] X.V := linearMap a
  have h := morphism_intertwines a
  exact ofMap L ⟨fun x v ↦ h.1 x v, h.2⟩

/-- Evaluation of a rational family of enveloping operators is a natural
transformation of functors on the ambient algebraic pair. -/
def envelopingEvaluation
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hA : AlgebraicPointsSeparate A) (E : GKModule.{u} P) (e : E.V →ₗ[ℂ] U)
    (he : ∀ y t, e (E.action y t) = (ι y : U) * e t - e t * ι y)
    (hp : ∀ (p : A →ₐ[ℂ] ℂ) (t : E.V), e (atPoint p E.coaction t) =
      atPoint p (EnvelopingCoaction.comodule P.adjoint hP) (e t))
    : tensorRight E hA ⟶ 𝟭 (GKModule.{u} P) where
  app := envelopingEvaluationMap (hP := hP) (hA := hA) (E := E) (e := e) (he := he) (hp := hp)
  naturality {X Y} f := by
    apply hom_ext
    apply TensorProduct.ext'
    intro v t
    exact (enveloping_action_natural (linearMap f) (morphism_intertwines f).1 (e t) v).symm

@[simp] theorem envelopingEvaluation_apply
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hA : AlgebraicPointsSeparate A) (E : GKModule.{u} P) (e : E.V →ₗ[ℂ] U)
    (he : ∀ y t, e (E.action y t) = (ι y : U) * e t - e t * ι y)
    (hp : ∀ (p : A →ₐ[ℂ] ℂ) (t : E.V), e (atPoint p E.coaction t) =
      atPoint p (EnvelopingCoaction.comodule P.adjoint hP) (e t))
    (X : GKModule.{u} P) (v : X.V) (t : E.V) :
    linearMap ((envelopingEvaluation (hP := hP) (hA := hA) (E := E) (e := e)
      (he := he) (hp := hp)).app X) (v ⊗ₜ[ℂ] t) = (ρ X) (e t) v :=
  rfl

end SamePair

end ClassicalFPP.GKModule
