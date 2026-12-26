import ClassicalFPP.ProductFirstLevel

/-! Interchange of two tensor products of representations. -/

noncomputable section

open Representation
open scoped TensorProduct

namespace ClassicalFPP

/-- An equivalence of ambient representations preserves occurrence. -/
theorem occurs_target_equiv {K A B C : Type*} [Group K]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C]
    {ρ : Representation ℂ K A}
    {σ : Representation ℂ K B}
    {κ : Representation ℂ K C}
    (E : ρ.Equiv σ) (h : Occurs κ ρ) : Occurs κ σ := by
  obtain ⟨f, hf⟩ := h
  refine ⟨E.toIntertwiningMap.comp f, ?_⟩
  intro hz
  apply hf
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  have hh := DFunLike.congr_fun hz x
  exact E.toLinearEquiv.injective (hh.trans E.toLinearEquiv.map_zero.symm)

/-- Tensoring an equivalence of representations with a fixed representation
gives an equivalence of tensor products. -/
def representationEquiv_tensorRight {K A B C : Type*} [Group K]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C]
    {ρ : Representation ℂ K A} {σ : Representation ℂ K B}
    (E : ρ.Equiv σ) (π : Representation ℂ K C) :
    (ρ.tprod π).Equiv (σ.tprod π) :=
  Representation.Equiv.mk
    (TensorProduct.congr E.toLinearEquiv (LinearEquiv.refl ℂ C))
    (E.toIntertwiningMap.rTensor π).2

variable {K U V W Z : Type*} [Group K]
  [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Z] [Module ℂ Z]

/-- The natural interchange of four tensor factors intertwines the
corresponding actions of the same group. -/
def tensorRepresentationInterchange
    (ρ : Representation ℂ K U) (σ : Representation ℂ K V)
    (π : Representation ℂ K W) (υ : Representation ℂ K Z) :
    ((ρ.tprod σ).tprod (π.tprod υ)).Equiv
      ((ρ.tprod π).tprod (σ.tprod υ)) :=
  .mk (TensorProduct.tensorTensorTensorComm ℂ U V W Z) (fun g => by
    ext u v w z
    simp)

variable {G H : Type*} [Group G] [Group H]

/-- Interchange for two representations of each factor of a product group. -/
def externalTensorRepresentationInterchange
    (ρ : Representation ℂ G U) (σ : Representation ℂ G V)
    (π : Representation ℂ H W) (υ : Representation ℂ H Z) :
    (Representation.tprod ((ρ.tprod σ).comp (MonoidHom.fst G H))
      ((π.tprod υ).comp (MonoidHom.snd G H))).Equiv
      ((Representation.tprod (ρ.comp (MonoidHom.fst G H))
        (π.comp (MonoidHom.snd G H))).tprod
        (Representation.tprod (σ.comp (MonoidHom.fst G H))
          (υ.comp (MonoidHom.snd G H)))) := by
  exact tensorRepresentationInterchange
    (ρ.comp (MonoidHom.fst G H)) (σ.comp (MonoidHom.fst G H))
    (π.comp (MonoidHom.snd G H)) (υ.comp (MonoidHom.snd G H))

/-- Occurrences in both factor tensor products yield an occurrence in the
tensor product of the two external representations. -/
theorem occurs_externalTensor_of_factor_tensors
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
    {U₁ U₂ V₁ V₂ : Type*}
    [AddCommGroup U₁] [Module ℂ U₁]
    [AddCommGroup U₂] [Module ℂ U₂]
    [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    (κ : Representation ℂ G U) (ξ : Representation ℂ H W)
    (ρ : Representation ℂ G U₁) (σ : Representation ℂ G U₂)
    (π : Representation ℂ H V₁) (υ : Representation ℂ H V₂)
    (hκ : Occurs κ (ρ.tprod σ))
    (hξ : Occurs ξ (π.tprod υ)) :
    Occurs (Representation.tprod (κ.comp (MonoidHom.fst G H))
      (ξ.comp (MonoidHom.snd G H)))
      ((Representation.tprod (ρ.comp (MonoidHom.fst G H))
        (π.comp (MonoidHom.snd G H))).tprod
        (Representation.tprod (σ.comp (MonoidHom.fst G H))
          (υ.comp (MonoidHom.snd G H)))) := by
  have h := (occurs_externalTensor_iff κ ξ (ρ.tprod σ) (π.tprod υ)).mpr
    ⟨hκ, hξ⟩
  let E := externalTensorRepresentationInterchange ρ σ π υ
  exact occurs_target_equiv E h

end ClassicalFPP
