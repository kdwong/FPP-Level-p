import ClassicalFPP.SectionSevenTensorAction

/-! Evaluation of compact sections on the lowest type. The
calculation is independent of the realization of the compact group. -/

noncomputable section
open Representation Module
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 380000
namespace ClassicalFPP.SectionSeven

variable {K A U V : Type} [Group K] [AddCommGroup A] [Module ℂ A]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- Evaluation at the identity, together with the differential in
the parameter direction on a fixed compact realization. -/
structure Restriction (α : Representation ℂ K A) (ρ : Representation ℂ K V) where
  F : Type
  [add : AddCommGroup F]
  [mod : Module ℂ F]
  ev : V →ₗ[ℂ] F
  separates : ∀ v, (∀ k, ev (ρ k v) = 0) → v = 0
  ζ : Dual ℂ A
  direction : A →ₗ[ℂ] End ℂ V
  covariant : ∀ k x v, ρ k (direction x v) = direction (α k x) (ρ k v)
  evaluation : ∀ x v, ev (direction x v) = ζ x • ev v

attribute [instance] Restriction.add Restriction.mod

namespace Restriction
variable {α : Representation ℂ K A} {ρ : Representation ℂ K V} (C : Restriction α ρ)
    {μ : Representation ℂ K U} (m : μ.IntertwiningMap ρ)

def derivativeMap : (α.tprod μ).IntertwiningMap ρ :=
  tensorAction α C.direction m C.covariant

theorem derivativeMap_apply (x : A) (u : U) :
    C.derivativeMap m (x ⊗ₜ[ℂ] u) = C.direction x (m u) := rfl

/-- The coefficient of the inducing fibre on the chosen copy. -/
def fibre (f : Dual ℂ C.F) : Dual ℂ U := f.comp (C.ev.comp m.toLinearMap)

theorem derivativeMap_evaluation (f : Dual ℂ C.F) (x : A) (u : U) :
    f (C.ev (C.derivativeMap m (x ⊗ₜ[ℂ] u))) = C.ζ x * C.fibre m f u := by
  rw [derivativeMap_apply, C.evaluation, map_smul]
  rfl

theorem fibre_nonzero (hm : m ≠ 0) : ∃ f, C.fibre m f ≠ 0 := by
  by_contra! hn
  apply hm
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro u
  change m u = 0
  apply C.separates
  intro k
  rw [← m.isIntertwining _ _ k u]
  apply (Module.Free.chooseBasis ℂ C.F).eval_injective
  apply LinearMap.ext
  intro f
  change C.fibre m f (μ k u) = f 0
  rw [hn, map_zero, LinearMap.zero_apply]

variable {W T : Type} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ K W}
  [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ A] [FiniteDimensional ℂ U]

/-- A nonzero equivariant contraction detects the projected
derivative on the specified irreducible compact type. -/
theorem detects (τ : Representation ℂ K T)
    (D : (α.dual.tprod μ.dual).IntertwiningMap σ)
    (f : Dual ℂ C.F) (q : σ.IntertwiningMap τ.dual)
    (hn : q (D (C.ζ ⊗ₜ[ℂ] C.fibre m f)) ≠ 0) :
    ∃ x : isotypic τ (α.tprod μ), C.ev (C.derivativeMap m x) ≠ 0 := by
  obtain ⟨x, hx⟩ := tensor_detects α μ τ
    (C.derivativeMap m).toLinearMap (q.comp D) (f.comp C.ev) C.ζ (C.fibre m f)
    (C.derivativeMap_evaluation m f) hn
  refine ⟨x, fun hz ↦ hx ?_⟩
  change f (C.ev (C.derivativeMap m x)) = 0
  rw [hz, map_zero]

end Restriction
end ClassicalFPP.SectionSeven
