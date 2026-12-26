import ClassicalFPP.ZuckermanTensorReciprocity
import ClassicalFPP.PairFiniteDualRestriction

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.GKModule

universe u

section Tensor

variable {C g : Type u} [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g]
  {P : PairCoordinates C g} (hC : AlgebraicPointsSeparate C)
  (T : GKModule.{u} P) [FiniteDimensional ℂ T.V]

/-- The counit of the finite-tensor adjunction is evaluation. -/
theorem tensorDualCounit_tmul (Y : GKModule.{u} P) (y : Y.V)
    (f : Module.Dual ℂ T.V) (t : T.V) :
    linearMap ((tensorDualAdjunction hC T).counit.app Y) ((y ⊗ₜ[ℂ] f) ⊗ₜ[ℂ] t) =
      f t • y := by
  rw [← Adjunction.homEquiv_symm_id, tensorDualAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact tensorDualEval_tmul hC T Y y f t

end Tensor

section Restriction

variable {C B g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : PairCoordinates C g} {Q : PairCoordinates B g}
  (r : PairCoordinates.CompactRestriction P Q)
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (T : GKModule.{u} P) [FiniteDimensional ℂ T.V]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "Res" => restrictCompactFunctor r
local notation "Γ" => zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap
local notation "T₀" => restrictCompact r T
local notation "G" => tensorRight (finiteDualModule hC T) hC
local notation "G₀" => tensorRight (finiteDualModule hB (T₀)) hB
local notation "F₀" => tensorRight (T₀) hB
local notation "a" => restrictCompactZuckermanAdjunction r hP
local notation "b" => tensorDualAdjunction hC T
local notation "c" => tensorDualAdjunction hB (T₀)
local notation "p" => zuckermanTensorDualIso r hC hB T hP
local notation "d" => restrictCompactTensorDualIso r hC hB T
local notation "e" => restrictCompactTensorIso r hC hB T

local instance zuckermanTensorCounitRestrictedFinite : FiniteDimensional ℂ (T₀).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Zuckerman tensor projection is adjoint to the Zuckerman counit
tensored with the restricted contragredient. -/
theorem zuckermanTensorDualIso_counit (Y : GKModule.{u} Q) :
    (Res).map ((p).hom.app Y) ≫ (a).counit.app ((G₀).obj Y) =
      (d).hom.app ((Γ).obj Y) ≫ (G₀).map ((a).counit.app Y) := by
  let W := (G).obj ((Γ).obj Y)
  let f := ((b).homEquiv W ((Γ).obj Y)).symm (𝟙 W)
  have h := zuckermanTensorDualIso_reciprocity r hC hB T hP W Y f
  have hf : ((b).homEquiv W ((Γ).obj Y)) f = 𝟙 W :=
    ((b).homEquiv W ((Γ).obj Y)).apply_symm_apply _
  rw [hf, Category.id_comp] at h
  have h₁ : (Res).map ((p).hom.app Y) ≫ (a).counit.app ((G₀).obj Y) =
      ((c).homEquiv ((Res).obj W) Y)
        ((e).inv.app W ≫ (Res).map f ≫ (a).counit.app Y) := by
    simpa only [Adjunction.homEquiv_counit] using h
  rw [h₁]
  apply ((c).homEquiv ((Res).obj W) Y).symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  let X := (Res).obj (tensorProduct W T hC)
  have he (z : (tensorProduct W T hC).V) : linearMap ((e).inv.app W) z = z := by
    have h := congrArg (fun m : X ⟶ X ↦ linearMap m z) ((e).app W).hom_inv_id
    change linearMap ((e).inv.app W) z = z at h
    exact h
  have hf' : f = (b).counit.app ((Γ).obj Y) := Adjunction.homEquiv_symm_id _ _
  rw [hf']
  apply hom_ext
  apply TensorProduct.ext'
  intro z t
  induction z using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero]
  | tmul y φ =>
    rw [linearMap_comp, LinearMap.comp_apply]
    erw [he ((y ⊗ₜ[ℂ] φ) ⊗ₜ[ℂ] t)]
    change linearMap ((a).counit.app Y)
        (linearMap ((b).counit.app ((Γ).obj Y)) ((y ⊗ₜ[ℂ] φ) ⊗ₜ[ℂ] t)) =
      linearMap ((c).counit.app Y)
        ((linearMap ((a).counit.app Y) y ⊗ₜ[ℂ] φ) ⊗ₜ[ℂ] t)
    rw [tensorDualCounit_tmul, tensorDualCounit_tmul, map_smul]
    rfl
  | add z z' hz hz' =>
    simp only [TensorProduct.add_tmul, map_add, hz, hz']

end Restriction

end ClassicalFPP.GKModule
