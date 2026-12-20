import ClassicalFPP.SeparatingPointRestriction
import ClassicalFPP.RationalCompactFactor
import ClassicalFPP.SectionFourPairCoordinateTransport
import Mathlib.RepresentationTheory.Intertwining

noncomputable section

open Representation WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

variable {K A U V : Type*} [Group K] [AddCommGroup A] [Module ℂ A]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (α : Representation ℂ K A) (τ : Representation ℂ K U) (σ : Representation ℂ K V)

/-- Taking the adjoint in the symmetric matrix factor gives a
surjection onto the lower compact type from the dual tensor
product. Its construction applies to algebraic point actions. -/
theorem exists_compactTensorContraction [IsIrreducible τ]
    (J : σ.IntertwiningMap (α.tprod τ)) (hJ : J ≠ 0) :
    ∃ B : (α.dual.tprod σ).IntertwiningMap τ, Function.Surjective B := by
  let E := TensorProduct.comm ℂ A U
  let f : Module.Dual ℂ A →ₗ[ℂ] (V →ₗ[ℂ] U) :=
    ((LinearMap.llcomp ℂ V (U ⊗[ℂ] A) U).flip (E.toLinearMap.comp J.toLinearMap)).comp
      LinearMap.tensorComponent
  let ψ := TensorProduct.lift f
  have hψ (φ : Module.Dual ℂ A) (v : V) :
      ψ (φ ⊗ₜ[ℂ] v) = LinearMap.tensorComponent φ (E (J v)) := rfl
  have hcov (g : K) (φ : Module.Dual ℂ A) (z : A ⊗[ℂ] U) :
      LinearMap.tensorComponent (α.dual g φ) (E ((α.tprod τ) g z)) =
        τ g (LinearMap.tensorComponent φ (E z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      simp only [E, Representation.tprod_apply, TensorProduct.map_tmul, TensorProduct.comm_tmul,
        LinearMap.tensorComponent_tmul, map_smul, Representation.dual_apply,
        Module.Dual.transpose_apply, LinearMap.comp_apply]
      rw [Representation.inv_self_apply]
  let B : (α.dual.tprod σ).IntertwiningMap τ :=
    ⟨ψ,fun g ↦ by
      apply TensorProduct.ext'
      intro φ v
      change ψ ((α.dual g φ) ⊗ₜ[ℂ] (σ g v)) = τ g (ψ (φ ⊗ₜ[ℂ] v))
      rw [hψ,hψ,J.isIntertwining]
      exact hcov g φ (J v)⟩
  have hB : B ≠ 0 := by
    intro h
    apply hJ
    ext v
    apply E.injective
    change E (J v) = E (0 : A ⊗[ℂ] U)
    rw [map_zero]
    apply CompactHecke.tensor_eq_of_components
    intro φ
    have hz := DFunLike.congr_fun h (φ ⊗ₜ[ℂ] v)
    change ψ (φ ⊗ₜ[ℂ] v) = 0 at hz
    simpa only [map_zero, ← hψ] using hz
  exact ⟨B, (IsIrreducible.surjective_or_eq_zero B).resolve_right hB⟩

/-- Recover the lower tensor coaction directly from the raised
constituent and the symmetric direction, retaining the other factors. -/
theorem exists_lowerTensor_coaction
    {B A U V W Z : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
    (hB : AlgebraicPointsSeparate B) (c : TauCeti.Comodule ℂ B A) (d : TauCeti.Comodule ℂ B Z)
    (τ : Representation ℂ (WithConv (B →ₐ[ℂ] ℂ)) U)
    (σ : Representation ℂ (WithConv (B →ₐ[ℂ] ℂ)) V)
    (ω : Representation ℂ (WithConv (B →ₐ[ℂ] ℂ)) W)
    (i : (σ.tprod ω).IntertwiningMap (pointRepresentation d)) (hi : Function.Injective i)
    (F : ((pointRepresentation c).dual.tprod σ).IntertwiningMap τ) (hF : Function.Surjective F) :
    ∃ D : TauCeti.Comodule ℂ B (U ⊗[ℂ] W), pointRepresentation D = τ.tprod ω := by
  let P := WithConv (B →ₐ[ℂ] ℂ)
  have hs : SeparatingPointFamily (fun p : P ↦ p.ofConv) :=
    fun x y h ↦ hB x y (fun p ↦ h (toConv p))
  obtain ⟨c₁,hc₁⟩ := coaction_of_injective (MonoidHom.id P) hs d (σ.tprod ω) i hi
  let c₀ := finiteDual c hB
  letI := c₀
  letI := c₁
  let C := TauCeti.Comodule.tensor ℂ B (Module.Dual ℂ A) (V ⊗[ℂ] W)
  let L : (Module.Dual ℂ A ⊗[ℂ] (V ⊗[ℂ] W)) →ₗ[ℂ] U ⊗[ℂ] W :=
    (F.toLinearMap.rTensor W).comp (TensorProduct.assoc ℂ (Module.Dual ℂ A) V W).symm.toLinearMap
  have hl (p : P) (φ : Module.Dual ℂ A) (z : V ⊗[ℂ] W) :
      L (atPoint p.ofConv C (φ ⊗ₜ[ℂ] z)) = (τ.tprod ω) p (L (φ ⊗ₜ[ℂ] z)) := by
    rw [atPoint_tensor]
    change L (atPoint p.ofConv c₀ φ ⊗ₜ[ℂ] atPoint ((MonoidHom.id P) p).ofConv c₁ z) = _
    rw [hc₁ p z]
    induction z using TensorProduct.induction_on with
    | zero => simp [L]
    | add x y hx hy => simpa only [map_add,TensorProduct.tmul_add,hx,hy]
    | tmul v w =>
      rw [Representation.tprod_apply, TensorProduct.map_tmul]
      have hd : atPoint p.ofConv c₀ φ = (pointRepresentation c).dual p φ := by
        ext u
        exact finiteDual_atPoint c hB p φ u
      rw [hd]
      change F (((pointRepresentation c).dual p φ) ⊗ₜ[ℂ] σ p v) ⊗ₜ[ℂ] ω p w =
        τ p (F (φ ⊗ₜ[ℂ] v)) ⊗ₜ[ℂ] ω p w
      exact congrArg (fun u ↦ u ⊗ₜ[ℂ] ω p w) (F.isIntertwining _ _ p (φ ⊗ₜ[ℂ] v))
  let Q : (pointRepresentation C).IntertwiningMap (τ.tprod ω) :=
    ⟨L,fun p ↦ by
      apply TensorProduct.ext'
      exact hl p⟩
  have hL : Function.Surjective Q :=
    (LinearMap.rTensor_surjective W hF).comp (TensorProduct.assoc ℂ (Module.Dual ℂ A) V W).symm.surjective
  obtain ⟨D,hD⟩ := coaction_of_surjective (MonoidHom.id P) hs C (τ.tprod ω) Q hL
  exact ⟨D,MonoidHom.ext fun p ↦ LinearMap.ext (hD p)⟩

/-- Fixing the second tensor factor gives a rational map after
restriction to the active compact subgroup. The tangent action
therefore differentiates only the first factor. -/
theorem compactTensorMap_restricted_differential
    {B C U V W : Type*} [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (q : B →ₐc[ℂ] C) (hC : AlgebraicPointsSeparate C)
    (c : TauCeti.Comodule ℂ C U) (d : TauCeti.Comodule ℂ B V)
    (τ : Representation ℂ (WithConv (B →ₐ[ℂ] ℂ)) U)
    (ω : Representation ℂ (WithConv (B →ₐ[ℂ] ℂ)) W)
    (hτ : ∀ p : C →ₐ[ℂ] ℂ, ∀ u, τ (toConv (p.comp q.toAlgHom)) u = atPoint p c u)
    (hω : ∀ p : C →ₐ[ℂ] ℂ, ∀ w, ω (toConv (p.comp q.toAlgHom)) w = w)
    (L : (τ.tprod ω).IntertwiningMap (pointRepresentation d))
    (X : AlgebraicGroupLieAlgebra ℂ C) (u : U) (w : W) :
    (letI := d; lieAction V (coordinateTangentMap q X) (L (u ⊗ₜ[ℂ] w))) =
      L ((letI := c; lieAction U X u) ⊗ₜ[ℂ] w) := by
  let f := L.toLinearMap.comp ((TensorProduct.mk ℂ U W).flip w)
  let d' := corestrictRationalComodule q.toCoalgHom d
  have hcol : (f.rTensor C).comp c.coact = d'.coact.comp f := by
    apply colinear_of_algebraicPoints hC
    intro p u
    change f (atPoint p c u) = LinearMap.tensorComponent p.toLinearMap
      (TensorProduct.map LinearMap.id q.toCoalgHom.toLinearMap (d.coact (f u)))
    rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
    have h := L.isIntertwining _ _ (toConv (p.comp q.toAlgHom)) (u ⊗ₜ[ℂ] w)
    change L (τ (toConv (p.comp q.toAlgHom)) u ⊗ₜ[ℂ] ω (toConv (p.comp q.toAlgHom)) w) =
      atPoint (p.comp q.toAlgHom) d (f u) at h
    rw [hτ,hω] at h
    exact h
  letI := c
  letI := d'
  let F : TauCeti.Comodule.Hom ℂ C U V := ⟨f,hcol⟩
  have he := differential_natural X F u
  change LinearMap.tensorComponent (tangentFunctional C X)
      (TensorProduct.map LinearMap.id q.toCoalgHom.toLinearMap (d.coact (f u))) = _ at he
  rw [LinearMap.tensorComponent_map,LinearMap.id_apply,← coordinateTangentMap_functional] at he
  exact he

end ClassicalFPP.SectionFour
