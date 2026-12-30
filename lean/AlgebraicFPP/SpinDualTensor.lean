import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourSignDualDetection
import ClassicalFPP.ProductRationalIsotypic

/-! The contragredient of the tensor of the defining compact type with
the compact spin type after restriction to the two row groups. -/

noncomputable section
open Module Representation ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 580000

namespace ClassicalFPP.SectionSeven

variable {H K U V W X Y : Type} [Group H] [Group K]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]

private def changeTensorFactors {α : Representation ℂ H U} {β : Representation ℂ H V}
    {γ : Representation ℂ H W} {δ : Representation ℂ H X}
    (e : α.Equiv β) (f : γ.Equiv δ) : (α.tprod γ).Equiv (β.tprod δ) := by
  refine .mk (TensorProduct.congr e.toLinearEquiv f.toLinearEquiv) fun g ↦ ?_
  apply TensorProduct.ext'
  intro x y
  exact congrArg₂ (fun (a : V) (b : X) ↦ a ⊗ₜ[ℂ] b)
    (e.toIntertwiningMap.isIntertwining _ _ g x)
    (f.toIntertwiningMap.isIntertwining _ _ g y)

variable {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]

def compactTensorDualRows
    (κ : K →* WithConv (A →ₐ[ℂ] ℂ)) (π : H →* K)
    (c : TauCeti.Comodule ℂ A U) (d : TauCeti.Comodule ℂ A V)
    {ρ : Representation ℂ H W} {α : Representation ℂ H X} {β : Representation ℂ H Y}
    (u : Representation.Equiv ((Representation.dual ((pointRepresentation c).comp κ)).comp π) ρ)
    (v : Representation.Equiv ((Representation.dual ((pointRepresentation d).comp κ)).comp π) (α.tprod β)) :
    letI := c
    letI := d
    Representation.Equiv
      ((Representation.dual ((pointRepresentation (TauCeti.Comodule.tensor ℂ A U V)).comp κ)).comp π)
      (α.tprod (ρ.tprod β)) := by
  letI := c
  letI := d
  rw [pointRepresentation_tensor]
  let r : Representation ℂ K U := (pointRepresentation c).comp κ
  let s : Representation ℂ K V := (pointRepresentation d).comp κ
  let E : Representation.Equiv (Representation.tprod (r.dual.comp π) (s.dual.comp π))
      ((r.tprod s).dual.comp π) :=
    .mk (TensorProduct.dualDistribEquiv ℂ U V) fun g ↦
      LinearMap.ext fun z ↦ dualDistribEquiv_tprod_intertwines r s (π g) z
  exact E.symm.trans ((changeTensorFactors u v).trans
    ((Representation.TensorProduct.assoc ρ α β).symm.trans
      ((changeTensorFactors (Representation.TensorProduct.comm ρ α)
        (Representation.Equiv.refl β)).trans (Representation.TensorProduct.assoc α ρ β))))

end ClassicalFPP.SectionSeven
