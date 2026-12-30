import SharedGK.Modules.Basic
import Mathlib.Algebra.Module.LinearMap.End

noncomputable section

namespace ClassicalFPP

section

variable {k N V W T : Type*} [CommRing k]
  [AddCommMonoid N] [Module k N]
  [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W]
  [AddCommMonoid T] [Module k T]

/-- An action on a subspace, together with its action on a quotient.
The two coefficient maps are not required to have the same codomain. -/
structure CoefficientActionLift (j : V →ₗ[k] W) (p : V →ₗ[k] T)
    (a : N →ₗ[k] Module.End k W) (b : N → Module.End k T) where
  action : N →ₗ[k] Module.End k V
  inclusion_comp (x : N) : j.comp (action x) = (a x).comp j
  quotient_comp (x : N) : p.comp (action x) = (b x).comp p

/-- When the inclusion is injective, a compatible endomorphism for each
argument determines a compatible linear action. -/
def CoefficientActionLift.ofPointwise (j : V →ₗ[k] W) (p : V →ₗ[k] T)
    (a : N →ₗ[k] Module.End k W) (b : N → Module.End k T)
    (hj : Function.Injective j)
    (h : ∀ x : N, ∃ d : Module.End k V,
      j.comp d = (a x).comp j ∧ p.comp d = (b x).comp p) :
    CoefficientActionLift j p a b := by
  let d (x : N) : Module.End k V := Classical.choose (h x)
  have hd (x : N) (v : V) : j (d x v) = a x (j v) :=
    LinearMap.congr_fun (Classical.choose_spec (h x)).1 v
  refine ⟨{ toFun := d, map_add' := ?_, map_smul' := ?_ }, fun x ↦ (Classical.choose_spec (h x)).1,
    fun x ↦ (Classical.choose_spec (h x)).2⟩
  · intro x y
    apply LinearMap.ext
    intro v
    apply hj
    simp only [LinearMap.add_apply, hd, map_add]
  · intro c x
    apply LinearMap.ext
    intro v
    apply hj
    simp only [LinearMap.smul_apply, hd, map_smul, RingHom.id_apply]

end

end ClassicalFPP
