import ClassicalFPP.LieRestrictionInduction
import ClassicalFPP.PairTensorCoinvariantAdjunction

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.PairModule

universe u

variable {B g h : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : AlgebraicPair B g} {Q : AlgebraicPair B h}
  (j : h →ₗ⁅ℂ⁆ g) (hj : j.comp Q.inclusion = P.inclusion)
  (ha : (j.toLinearMap.rTensor B).comp Q.adjoint.coact =
    P.adjoint.coact.comp j.toLinearMap)
  (hB : AlgebraicPointsSeparate B)

local notation "R" => restrictLieFunctor j hj ha

set_option backward.isDefEq.respectTransparency false in
private def restrictLieTensorIsoApp (X T : PairModule.{u} P) :
    (R).obj (tensorProduct X T hB) ≅ tensorProduct ((R).obj X) ((R).obj T) hB := by
  refine isoOfLinearEquiv (LinearEquiv.refl ℂ _) ⟨?_, ?_⟩
  · intro x
    have hx : ((R).obj (tensorProduct X T hB)).action x =
        (tensorProduct ((R).obj X) ((R).obj T) hB).action x := by
      apply TensorProduct.ext'
      intro v w
      change (tensorProduct X T hB).action (j x) (v ⊗ₜ[ℂ] w) =
        (tensorProduct ((R).obj X) ((R).obj T) hB).action x (v ⊗ₜ[ℂ] w)
      rw [tensorProduct_action_tmul, tensorProduct_action_tmul]
      rfl
    exact LinearMap.congr_fun hx
  · change _ = (TensorProduct.map (LinearMap.id : X.V ⊗[ℂ] T.V →ₗ[ℂ] _) LinearMap.id).comp _
    rw [TensorProduct.map_id, LinearMap.id_comp]
    rfl

/-- Restriction of a Lie algebra action commutes with tensor products. -/
def restrictLieTensorIso (T : PairModule.{u} P) :
    tensorRight T hB ⋙ (R) ≅ (R) ⋙ tensorRight ((R).obj T) hB :=
  NatIso.ofComponents (fun X ↦ restrictLieTensorIsoApp j hj ha hB X T)
    (fun _ ↦ hom_ext rfl)

variable (T : PairModule.{u} P) [FiniteDimensional ℂ T.V]

local instance restrictLieFinite : FiniteDimensional ℂ ((R).obj T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

set_option backward.isDefEq.respectTransparency false in
/-- The finite contragredient commutes with restriction of the Lie action. -/
def restrictLieFiniteDualIso :
    (R).obj (finiteDualModule hB T) ≅ finiteDualModule hB ((R).obj T) := by
  refine isoOfLinearEquiv (LinearEquiv.refl ℂ _) ⟨?_, ?_⟩
  · intro x f
    apply LinearMap.ext
    intro v
    exact (finiteDualModule_action_apply hB T (j x) f v).trans
      (finiteDualModule_action_apply hB ((R).obj T) x f v).symm
  · change _ = (TensorProduct.map (LinearMap.id : Module.Dual ℂ T.V →ₗ[ℂ] _) LinearMap.id).comp _
    rw [TensorProduct.map_id, LinearMap.id_comp]
    rfl

/-- Restriction commutes with tensoring by a finite contragredient. -/
def restrictLieTensorDualIso :
    tensorRight (finiteDualModule hB T) hB ⋙ (R) ≅
      (R) ⋙ tensorRight (finiteDualModule hB ((R).obj T)) hB :=
  restrictLieTensorIso j hj ha hB (finiteDualModule hB T) ≪≫
    Functor.isoWhiskerLeft (R) (tensorRightFactorIso hB (restrictLieFiniteDualIso j hj ha hB T))

end ClassicalFPP.PairModule
