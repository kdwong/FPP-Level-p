import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCompactSupport

/-! Restriction to simultaneous weights of the two compact rows. -/
noncomputable section
open Module ClassicalFPP.SpinClifford
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 690000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
namespace CompactPlane
variable {r : ℕ} {l : Fin r → ℕ}
  {V X Y W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]

variable {j : Fin r} {T : Fin r → End ℂ Y} {S : Fin r → End ℂ W}
    {R : Fin r → End ℂ X} {f : Y →ₗ[ℂ] W}

theorem Strings.spectrum (h : Strings l R)
    {x : X} (hx : x ≠ 0) (i : Fin r) {p : ℤ} (he : R i x = (p:ℂ) • x) :
    ∃ n : ℕ, |p| = (l i:ℤ) + 2*n := by
  obtain ⟨a,n,g,hg,hg'⟩ := h _ hx
  have h' := hg' i x
  rw [he,map_smul] at h'
  have hp : p = stringWeight l a n i := by exact_mod_cast smul_left_injective ℂ hg h'
  exact ⟨n i,by rw [hp,string_abs]⟩

theorem strings_of_projections (π : (Fin r → ℤˣ) → (Fin r → ℕ) → X →ₗ[ℂ] V)
    (hπ : ∀ x, (∀ a n, π a n x = 0) → x = 0)
    (he : ∀ i a n x, π a n (R i x) = (stringWeight l a n i:ℂ) • π a n x) :
    Strings l R := by
  intro x hx
  obtain ⟨a,n,hn⟩ : ∃ a n, π a n x ≠ 0 := by
    by_contra! hz
    exact hx (hπ _ hz)
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one ℂ hn
  refine ⟨a,n,(g.comp (π a n)).smulRight x,?_,fun i y ↦ ?_⟩
  · simpa only [LinearMap.smulRight_apply,LinearMap.comp_apply,hg,one_smul] using hx
  simp only [LinearMap.smulRight_apply,LinearMap.comp_apply,he,map_smul,smul_eq_mul,mul_smul]

end CompactPlane

open Representation TauCeti.Comodule CompactPlane
variable {r : ℕ} {l : Fin r → ℕ}
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {L M V X R : Type} [AddCommGroup L] [Module ℂ L]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup R] [Module ℂ R]
  {A G : Type} [Fintype A] [Group G]
  {F : CliffordAlgebra (form A) →ₐ[ℂ] End ℂ X}
  {e : PairedAxes r A} {θ : ℂ} {δ : Representation ℂ G R}
  {u : V} {b : V →ₗ[ℂ] X →ₗ[ℂ] M} {H : Fin r → End ℂ V}
  {c : TauCeti.Comodule ℂ B M} {d : TauCeti.Comodule ℂ B L}


theorem PlaneFibre.strings (T : PlaneFibre l u F e θ δ b H c d) :
    Strings l (fun i ↦ (1/2:ℂ) • rowAction d (T.rotation i)) := by
  apply strings_of_projections T.pr T.separate
  intro i a n y
  rw [LinearMap.smul_apply,map_smul,T.weight]
  push_cast
  module

#print axioms PlaneFibre.strings
end ClassicalFPP.SectionSeven
