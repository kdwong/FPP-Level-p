import SharedGK.Modules.Basic
import ClassicalFPP.ZuckermanDerived
import ClassicalFPP.InjectiveCorestriction

/-! Injective evaluation in degree zero for dense compact restriction. -/
noncomputable section
open CategoryTheory ModuleCat Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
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
  (c : GKCoordinates.CompactRestriction P Q)

local notation "r" => c.coordinate.toCoalgHom.toLinearMap
local notation "Γ" => zuckermanFunctor.{0,0} (Q := Q) R.preservesBracket r

theorem zuckerman_evaluation_injective (h : Function.Injective c.coordinate)
    (Z : Representations.{0} Q) :
    Function.Injective (Z.zuckermanCounit.{0,0} R.preservesBracket r) := by
  intro u v huv
  apply RationalAdjunction.cofreeInclusion_injective Z R.preservesBracket Z.action
    LinearMap.id r
  apply TensorProduct.map_injective_of_flat_flat LinearMap.id r Function.injective_id h
  exact (RationalAdjunction.counit_cofreeTensor Z R.preservesBracket Z.action
    LinearMap.id r u).symm.trans ((congrArg Z.coact huv).trans
      (RationalAdjunction.counit_cofreeTensor Z R.preservesBracket Z.action LinearMap.id r v))

theorem derived_zero_iso (Z : Representations.{0} Q) {U : Representations.{0} P}
    (hU : IsDerivedZuckerman r 0 Z U) :
    Nonempty (U ≅ Z.zuckermanModule.{0,0} R.preservesBracket r) := by
  letI := enoughInjectives S.preservesBracket
  letI : (Γ).IsRightAdjoint := (restrictCompactZuckermanAdjunction c
    R.preservesBracket).isRightAdjoint
  obtain ⟨e⟩ := isDerivedZuckerman_nonempty_iso R.preservesBracket S.preservesBracket r hU
  exact ⟨e ≪≫ (Γ).rightDerivedZeroIsoSelf.app Z⟩

theorem iso_linear_injective {U V : Representations.{0} P} (e : U ≅ V) :
    Function.Injective (linearMap e.hom) := by
  have h : (linearMap e.inv).comp (linearMap e.hom) = LinearMap.id :=
    congrArg linearMap e.hom_inv_id
  exact Function.LeftInverse.injective fun u ↦ LinearMap.congr_fun h u

/-- For an injective homomorphism of compact coordinate algebras,
degree-zero Zuckerman evaluation is injective. -/
theorem derived_zero_embedding (h : Function.Injective c.coordinate)
    (Z : Representations.{0} Q) {U : Representations.{0} P}
    (hU : IsDerivedZuckerman r 0 Z U) :
    ∃ f : U.V →ₗ[ℂ] Z.V, Function.Injective f ∧
      ∀ x v, f (U.action x v) = Z.action x (f v) := by
  obtain ⟨e⟩ := derived_zero_iso c Z hU
  let E := Z.zuckermanCounit.{0,0} R.preservesBracket r
  refine ⟨E.comp (linearMap e.hom),
    (zuckerman_evaluation_injective c h Z).comp (iso_linear_injective e),?_⟩
  intro x v
  have he : linearMap e.hom (U.action x v) =
      (Z.zuckermanModule.{0,0} R.preservesBracket r).action x (linearMap e.hom v) :=
    (morphism_intertwines e.hom).1 x v
  rw [LinearMap.comp_apply,he]
  exact (isZuckerman_zuckermanModule.{0,0} Z R.preservesBracket r).1.1 x _

end Representations

end ClassicalFPP
