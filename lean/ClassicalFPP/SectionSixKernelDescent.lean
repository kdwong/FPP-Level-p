import ClassicalFPP.InjectiveCorestriction
import ClassicalFPP.RationalPointSeparation
import ClassicalFPP.RationalFiniteDual

/-! Rational representations of the quotient by the kernel of a central covering. -/

noncomputable section
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {A B V : Type*} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V]

private theorem descends_of_coaction
    (φ : A →ₗc[ℂ] B) (hφ : Function.Injective φ)
    (c : TauCeti.Comodule ℂ B V) (d : V →ₗ[ℂ] V ⊗[ℂ] A)
    (hd : φ.toLinearMap.lTensor V ∘ₗ d = c.coact) :
    ∃ a : TauCeti.Comodule ℂ A V, corestrictRationalComodule φ a = c := by
  let _ := c
  let a : TauCeti.Comodule ℂ A V :=
    { coact := d
      coassoc := by
        apply LinearMap.ext
        intro v
        apply TensorProduct.map_injective_of_flat_flat LinearMap.id
          (TensorProduct.map φ.toLinearMap φ.toLinearMap) Function.injective_id
          (TensorProduct.map_injective_of_flat_flat _ _ hφ hφ)
        have h := coassoc_apply (R := ℂ) (C := B) v
        rw [← hd, LinearMap.comp_apply, LinearMap.assoc_rTensor_lTensor_comp] at h
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [h, ← LinearMap.lTensor_def, ← LinearMap.lTensor_comp_apply,
          ← φ.map_comp_comul, LinearMap.lTensor_comp_apply]
      lTensor_counit_comp_coact := by
        have h := c.lTensor_counit_comp_coact
        rw [← hd, ← LinearMap.comp_assoc, ← LinearMap.lTensor_comp, φ.counit_comp] at h
        exact h }
  exact ⟨a, TauCeti.Comodule.ext hd⟩

private def coefficient (f : Module.Dual ℂ V) (z : V ⊗[ℂ] B) : B :=
  LinearMap.tensorComponent f (TensorProduct.comm ℂ V B z)

private theorem coefficient_point (f : Module.Dual ℂ V) (z : V ⊗[ℂ] B) (k : B →ₐ[ℂ] ℂ) :
    k (coefficient f z) = f (LinearMap.tensorComponent k.toLinearMap z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp [coefficient]
  | add x y hx hy => simp only [coefficient, map_add] at *; rw [hx, hy]
  | tmul v b => simp [coefficient, LinearMap.tensorComponent_tmul, mul_comm]

private theorem coefficient_map (f : Module.Dual ℂ V) (z : V ⊗[ℂ] B) (p : B →ₗ[ℂ] B) :
    coefficient f (p.lTensor V z) = p (coefficient f z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp [coefficient]
  | add x y hx hy => simp only [coefficient, map_add] at *; rw [hx, hy]
  | tmul v b => simp [coefficient, LinearMap.tensorComponent_tmul]

/-- The regular functions on the quotient pull back to every regular
function invariant under right translation by the kernel. -/
def QuotientCoordinates (φ : A →ₐc[ℂ] B) : Prop :=
  ∀ b : B, (∀ p k : WithConv (B →ₐ[ℂ] ℂ),
    WithConv.toConv (k.ofConv.comp φ.toAlgHom) = 1 →
      (p * k).ofConv b = p.ofConv b) → ∃ a, φ a = b

/-- A rational compact action trivial on the kernel descends on its
original vector space. The space need not be finite dimensional. -/
theorem descends_of_kernel (φ : A →ₐc[ℂ] B) (hφ : Function.Injective φ)
    (hq : QuotientCoordinates φ) (c : TauCeti.Comodule ℂ B V)
    (hk : ∀ k : WithConv (B →ₐ[ℂ] ℂ), WithConv.toConv (k.ofConv.comp φ.toAlgHom) = 1 →
      ∀ v, atPoint k.ofConv c v = v) :
    ∃ a : TauCeti.Comodule ℂ A V, corestrictRationalComodule φ.toCoalgHom a = c := by
  have hc (v : V) (f : Module.Dual ℂ V) : ∃ a, φ a = coefficient f (c.coact v) := by
    refine hq _ ?_
    intro p k h
    rw [coefficient_point, coefficient_point]
    change f (atPoint (p * k).ofConv c v) = f (atPoint p.ofConv c v)
    rw [atPoint_convMul, hk k h]
  let i := φ.toCoalgHom.toLinearMap
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hφ)
  refine descends_of_coaction φ.toCoalgHom hφ c (r.lTensor V ∘ₗ c.coact) ?_
  rw [← LinearMap.comp_assoc, ← LinearMap.lTensor_comp]
  apply LinearMap.ext
  intro v
  apply (TensorProduct.comm ℂ V B).injective
  apply CompactHecke.tensor_eq_of_components
  intro f
  change coefficient f ((i.comp r).lTensor V (c.coact v)) = coefficient f (c.coact v)
  obtain ⟨a, ha⟩ := hc v f
  change i a = _ at ha
  rw [coefficient_map, ← ha, LinearMap.comp_apply, ← LinearMap.comp_apply r i, hr,
    LinearMap.id_apply]

end ClassicalFPP.SectionSix
