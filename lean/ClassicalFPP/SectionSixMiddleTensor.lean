import ClassicalFPP.SectionSixFiniteTypes

/-! A compact tensor operation preserving the first and last factors. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K G U A B C D W : Type} [Group K] [AddCommGroup G] [Module ℂ G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ K G} {δ : Representation ℂ K U}
  {α : Representation ℂ K A} {β : Representation ℂ K B}
  {γ : Representation ℂ K C} {η : Representation ℂ K D} {ω : Representation ℂ K W}

/-- Apply the intertwiner to the small defining factor and the
first exterior column. The large factor and later columns are fixed. -/
def middleTensor (x : π.IntertwiningMap (α.tprod β))
    (y : δ.IntertwiningMap (γ.tprod ω)) (d : (β.tprod γ).IntertwiningMap η) :
    (π.tprod δ).IntertwiningMap (α.tprod (η.tprod ω)) :=
  let a := (Representation.TensorProduct.assoc α β (γ.tprod ω)).toIntertwiningMap
  let b := (Representation.TensorProduct.assoc β γ ω).symm.toIntertwiningMap
  (((d.rTensor ω).comp b).lTensor α).comp (a.comp (x.tensor y))

theorem middleTensor_apply (x : π.IntertwiningMap (α.tprod β))
    (y : δ.IntertwiningMap (γ.tprod ω)) (d : (β.tprod γ).IntertwiningMap η)
    {g : G} {u : U} {a : A} {b : B} {c : C} {w : W}
    (hx : x g = a ⊗ₜ[ℂ] b) (hy : y u = c ⊗ₜ[ℂ] w) :
    middleTensor x y d (g ⊗ₜ[ℂ] u) = a ⊗ₜ[ℂ] (d (b ⊗ₜ[ℂ] c) ⊗ₜ[ℂ] w) := by
  unfold middleTensor
  simp only [IntertwiningMap.comp_apply]
  have he : (x.tensor y) (g ⊗ₜ[ℂ] u) = (a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] w) := by
    change TensorProduct.map x.toLinearMap y.toLinearMap (g ⊗ₜ[ℂ] u) = _
    rw [TensorProduct.map_tmul]
    exact congrArg₂ (fun r s ↦ r ⊗ₜ[ℂ] s) hx hy
  rw [he]
  rfl

end ClassicalFPP.SectionSix
