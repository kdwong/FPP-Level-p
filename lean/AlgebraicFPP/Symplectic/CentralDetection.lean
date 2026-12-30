import ClassicalFPP.SectionFourZuckermanCentralAction
import ClassicalFPP.SectionFourMatrixCharacterReindex

/-! Detection of a central character by a relative coefficient. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A B g h : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing h] [LieAlgebra ℂ h] {P : GKCoordinates A g} [P.Presentation]
  {Q : GKCoordinates B g} [Q.Presentation]

local notation "Zg" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)
local notation "Zh" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ h)

theorem character_of_detecting_coefficient
    (hp : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hfixed : ∀ z : Zg,
      (EnvelopingCoaction.comodule P.adjoint hp).coact z.val = z.val ⊗ₜ[ℂ] (1 : A))
    (X : Representations.{u} P) {W : Type u} [AddCommGroup W] [Module ℂ W]
    (F : X.V →ₗ[ℂ] W)
    (hF : ∀ f : X.V →ₗ[ℂ] X.V, X.Intertwines X f → (∀ v, F (f v) = 0) → f = 0)
    (e : g ≃ₗ⁅ℂ⁆ h) (χ : Zh →ₐ[ℂ] ℂ)
    (he : ∀ z : Zh, ∀ v,
      F (UniversalEnvelopingAlgebra.lift ℂ (X.action.comp e.symm.toLieHom) z.val v) =
        χ z • F v) :
    HasInfinitesimalCharacter X.action (χ.comp (envelopingCenterMapOfLieEquiv e)) := by
  let E := TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ e
  let a := X.action.comp e.symm.toLieHom
  have hl : (UniversalEnvelopingAlgebra.lift ℂ a).comp E.toAlgHom =
      UniversalEnvelopingAlgebra.lift ℂ X.action := by
    apply (UniversalEnvelopingAlgebra.lift_unique ℂ _ _).mp
    funext x
    change UniversalEnvelopingAlgebra.lift ℂ a (E (UniversalEnvelopingAlgebra.ι ℂ x)) = X.action x
    rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι,UniversalEnvelopingAlgebra.lift_ι_apply]
    exact congrArg X.action (e.symm_apply_apply x)
  intro z v
  let c := χ (envelopingCenterMapOfLieEquiv e z)
  let t : Zg := z - algebraMap ℂ _ c
  let f := envelopingCentralMap hp t (hfixed t) X
  have ht (w : X.V) : linearMap f w =
      UniversalEnvelopingAlgebra.lift ℂ X.action z.val w - c • w := by
    change UniversalEnvelopingAlgebra.lift ℂ X.action (z.val - algebraMap ℂ _ c) w = _
    rw [map_sub,AlgHom.commutes,LinearMap.sub_apply,Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply,Module.End.one_apply]
  have hz : linearMap f = 0 := by
    apply hF _ (morphism_intertwines f)
    intro w
    rw [ht,map_sub,map_smul,← hl,sub_eq_zero]
    exact he (envelopingCenterMapOfLieEquiv e z) w
  exact sub_eq_zero.mp ((ht v).symm.trans (LinearMap.congr_fun hz v))

end ClassicalFPP.Representations
