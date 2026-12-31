import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneHopfKernel
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Basic

/-! Equality of the fields of rational functions for a morphism of
connected algebraic groups with trivial kernel. -/
noncomputable section
open CategoryTheory TauCeti TauCeti.Comodule WithConv
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 470000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.InvariantDifferentials
open RationalComodule
variable {A C : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing C] [HopfAlgebra ℂ C]
  [Algebra.FiniteType ℂ A] (w : C →ₐc[ℂ] A)

variable (hw : ∀ p : WithConv (A →ₐ[ℂ] ℂ),
    p.ofConv.comp w.toAlgHom = (1 : WithConv (C →ₐ[ℂ] ℂ)).ofConv → p = 1)

include hw in
theorem cancel_points {R : Type} [CommRing R] [Algebra ℂ R]
    (f g : A →ₐ[ℂ] R) (h : ∀ x, f (w x) = g (w x)) : f = g := by
  let m : WithConv (A →ₐ[ℂ] R) →* WithConv (C →ₐ[ℂ] R) :=
    { toFun p := toConv (p.ofConv.comp w.toAlgHom)
      map_one' := by
        apply WithConv.ext
        apply AlgHom.ext
        intro x
        change algebraMap ℂ R (Coalgebra.counit (R := ℂ) (w x)) = _
        rw [CoalgHomClass.counit_comp_apply]
        rfl
      map_mul' p q := congrArg WithConv.toConv (AlgHom.convMul_comp_bialgHom_distrib p q w) }
  have he : m (toConv f * (toConv g)⁻¹) = 1 := by
    rw [map_mul,map_inv,mul_inv_eq_one]
    exact congrArg WithConv.toConv (AlgHom.ext (φ₁ := f.comp w.toAlgHom) (φ₂ := g.comp w.toAlgHom) h)
  exact congrArg WithConv.ofConv (mul_inv_eq_one.mp
    (kernel_all_algebras w hw _ (congrArg WithConv.ofConv he)))

private theorem field_tensor {L : Type} [Field L] [Algebra ℂ L]
    (D : IntermediateField ℂ L) (x : L) (hx : x ⊗ₜ[D] (1 : L) = (1 : L) ⊗ₜ[D] x) : x ∈ D := by
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one D (one_ne_zero : (1 : L) ≠ 0)
  have he := congrArg (LinearMap.tensorComponent φ) hx
  rw [LinearMap.tensorComponent_tmul,LinearMap.tensorComponent_tmul,hφ,one_smul,
    Algebra.smul_def,mul_one] at he
  rw [he]
  exact (φ x).property

include hw in
theorem quotient_fraction {L : Type} [Field L] [Algebra ℂ L] (i : A →ₐ[ℂ] L)
    (x : A) : i x ∈ IntermediateField.adjoin ℂ (Set.range (fun a ↦ i (w a))) := by
  let D := IntermediateField.adjoin ℂ (Set.range (fun a ↦ i (w a)))
  let f := (Algebra.TensorProduct.includeLeft : L →ₐ[D] L ⊗[D] L).restrictScalars ℂ
  let g := (Algebra.TensorProduct.includeRight : L →ₐ[D] L ⊗[D] L).restrictScalars ℂ
  have he : f.comp i = g.comp i := by
    apply cancel_points w hw
    intro a
    let d : D := ⟨i (w a),IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self a)⟩
    have hh : i (w a) = d • (1 : L) := (show d • (1:L) = i (w a) by
      rw [Algebra.smul_def,mul_one]; rfl).symm
    change i (w a) ⊗ₜ[D] (1:L) = (1:L) ⊗ₜ[D] i (w a)
    rw [hh,TensorProduct.smul_tmul]
  exact field_tensor D _ (DFunLike.congr_fun he x)

#print axioms quotient_fraction
end ClassicalFPP.ABPTV.InvariantDifferentials
