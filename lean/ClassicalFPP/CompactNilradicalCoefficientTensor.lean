import ClassicalFPP.CompactNilradicalExteriorFiltration

noncomputable section

open ClassicalFPP.LieCochain ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (X : Representations.{u} Q.ambientPair)

local notation "N" => P.k.comap Q.u.incl
local notation "T" => Q.u ⧸ (N).toSubmodule
local notation "E" => fun r ↦ ⋀[ℂ]^r T
local notation "W" => fun r ↦ Module.Dual ℂ (E r)
local notation "A" => Q.compactRadical_transverseExteriorDualAction
local notation "F" => fun r ↦ dualTensorHomEquiv ℂ (E r) X.V

private local instance exteriorFinite (r : ℕ) : FiniteDimensional ℂ (E r) :=
  Module.Finite.of_basis ((Module.finBasis ℂ T).exteriorPower r)

private theorem dualTensorHom_diagonal
    {D V : Type*} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    [AddCommGroup V] [Module ℂ V] (d : Module.End ℂ D) (b : Module.End ℂ V)
    (z : Module.Dual ℂ D ⊗[ℂ] V) (v : D) :
    dualTensorHomEquiv ℂ D V
        (((-d.dualMap).rTensor V) z + (b.lTensor (Module.Dual ℂ D)) z) v =
      b (dualTensorHomEquiv ℂ D V z v) - dualTensorHomEquiv ℂ D V z (d v) := by
  let e := dualTensorHomEquiv ℂ D V
  have he (f : Module.Dual ℂ D) (y : V) (w : D) : e (f ⊗ₜ[ℂ] y) w = (f w) • y :=
    dualTensorHom_apply f w y
  change e ((-d.dualMap).rTensor V z + b.lTensor (Module.Dual ℂ D) z) v =
    b (e z v) - e z (d v)
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f y =>
    simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add, LinearMap.add_apply,
      he, LinearMap.neg_apply, LinearMap.dualMap_apply, map_smul, neg_smul, sub_eq_add_neg]
    exact add_comm _ _
  | add z₁ z₂ h₁ h₂ =>
    let a := (-d.dualMap).rTensor V
    let t := b.lTensor (Module.Dual ℂ D)
    have h : a (z₁ + z₂) + t (z₁ + z₂) = (a z₁ + t z₁) + (a z₂ + t z₂) := by
      rw [a.map_add, t.map_add, add_add_add_comm]
    change e (a (z₁ + z₂) + t (z₁ + z₂)) v = _
    rw [h, e.map_add, LinearMap.add_apply, h₁, h₂]
    simp only [map_add, LinearMap.add_apply]
    abel

/-- Evaluation identifies the compact nilradical action on exterior-power
homomorphisms with the diagonal action on the dual exterior tensor product. -/
theorem compactRadicalCochainCoefficient_tensor (r : ℕ) (x : N) (z : W r ⊗[ℂ] X.V) :
    F r ((A r x).rTensor X.V z + (X.action (Q.u.incl x)).lTensor (W r) z) =
      Q.compactRadicalCochainCoefficient X r x (F r z) := by
  apply LinearMap.ext
  intro v
  exact dualTensorHom_diagonal (exteriorAction (quotientAdjointLieHom (N) x) r)
    (X.action (Q.u.incl x)) z v

private theorem dualTensorHom_colinear
    {D V : Type*} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ B D)
    (d : TauCeti.Comodule ℂ B V) (hB : AlgebraicPointsSeparate B) :
    let e := dualTensorHomEquiv ℂ D V
    (e.toLinearMap.rTensor B).comp (dualHomComodule c d hB).coact =
      (homComodule c d hB).coact.comp e.toLinearMap := by
  let e := dualTensorHomEquiv ℂ D V
  let src := dualHomComodule c d hB
  let tgt := homComodule c d hB
  apply colinear_of_algebraicPoints hB (c := src) (d := tgt)
  intro p z
  change e (atPoint p src z) = atPoint p tgt (e z)
  apply e.symm.injective
  rw [e.symm_apply_apply]
  have he := atPoint_natural p e.symm.toLinearMap
    (transportHom src e.symm).map_coact (e z)
  change atPoint p src (e.symm (e z)) = e.symm (atPoint p tgt (e z)) at he
  rw [e.symm_apply_apply] at he
  exact he

variable (hB : AlgebraicPointsSeparate B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))

local notation "cE" => fun r ↦ exteriorPowerComodule (Q.transverseRadicalCoaction hB hC) r

/-- The same evaluation identifies the rational compact Levi coactions
on the tensor product and on the mixed cochain coefficient. -/
theorem compactRadicalCochainCoefficient_tensor_colinear (r : ℕ) :
    let d := dualHomComodule (cE r) X.coaction hB
    let c := homComodule (cE r) X.coaction hB
    ((F r).toLinearMap.rTensor B).comp d.coact = c.coact.comp (F r).toLinearMap :=
  dualTensorHom_colinear (cE r) X.coaction hB

end ClassicalFPP.ProperThetaStableParabolic
