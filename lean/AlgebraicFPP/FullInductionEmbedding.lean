import AlgebraicFPP.FullParabolicCounit
import AlgebraicFPP.ZuckermanZeroEmbedding

/-! Evaluation on the original representation for the full parabolic. -/
noncomputable section
open CategoryTheory ModuleCat Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]

namespace Representations

variable {P : GKCoordinates A g} [R : P.Presentation]
  {Q : GKCoordinates B g} [S : Q.Presentation]
  {p : LieSubalgebra ℂ g} {L : GKCoordinates B p} [L.Presentation]
  {Z : Representations.{0} L} {M : Representations.{0} Q}

theorem IsCoinduced.injective_of_top (h : IsCoinduced p.incl Z M) (hp : p = ⊤) :
    ∃ f : M.V →ₗ[ℂ] Z.V, Function.Injective f ∧
      ∀ x : p, ∀ v, f (M.action x.val v) = Z.action x (f v) := by
  obtain ⟨e⟩ := h.nonempty_iso
    (RationalCoinduction.isCoinduced.{0,0,0} p Z S.preservesBracket) (Iso.refl _)
  let E := RationalCoinduction.evaluation.{0,0,0} p Z S.preservesBracket
  refine ⟨E.comp (linearMap e.hom),
    (RationalCoinduction.evaluation_injective_of_top p Z S.preservesBracket hp).comp
      (iso_linear_injective e),?_⟩
  intro x v
  have he : linearMap e.hom (M.action x.val v) =
      (RationalCoinduction.coinduced.{0,0,0} p Z S.preservesBracket).action x.val
        (linearMap e.hom v) := (morphism_intertwines e.hom).1 x.val v
  rw [LinearMap.comp_apply,he]
  exact (RationalCoinduction.evaluation_isCounit.{0,0,0} p Z S.preservesBracket).1.1 x _

/-- Degree-zero evaluation followed by the ordinary parabolic counit. -/
theorem full_induction_embedding (c : GKCoordinates.CompactRestriction P Q)
    (hc : Function.Injective c.coordinate) (hp : p = ⊤)
    (hM : IsCoinduced p.incl Z M) {X : Representations.{0} P}
    (hX : IsDerivedZuckerman c.coordinate.toCoalgHom.toLinearMap 0 M X) :
    ∃ f : X.V →ₗ[ℂ] Z.V, Function.Injective f ∧
      ∀ x : p, ∀ v, f (X.action x.val v) = Z.action x (f v) := by
  obtain ⟨u,hu,eu⟩ := derived_zero_embedding c hc M hX
  obtain ⟨v,hv,ev⟩ := hM.injective_of_top hp
  exact ⟨v.comp u,hv.comp hu,fun x w ↦ by simp only [LinearMap.comp_apply,eu,ev]⟩

end Representations

end ClassicalFPP
