import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRotationDual
import AlgebraicFPP.PlaneCompactRows

/-! Separation and isolation of the initial oriented coefficient. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

namespace ClassicalFPP.SectionSeven
open SectionSix


namespace PlaneRotation

attribute [local instance 100] LieRing.ofAssociativeRing


variable {r : ℕ} (l : Fin r → ℕ)
def spectrum (t : (Fin r → ℤˣ) × (Fin r → ℕ)) (i : Fin r) : ℂ :=
  ((2 * stringWeight l t.1 t.2 i : ℤ) : ℂ)

theorem initial (i : Fin r) : spectrum l (1,0) i = 2 * l i := by
  simp [spectrum,stringWeight]

variable (hl : ∀ i, 2 ≤ l i)

include hl in
theorem unique (t) (h : spectrum l t = spectrum l (1,0)) : t = (1,0) := by
  have eq (i : Fin r) : t.1 i = 1 ∧ t.2 i = 0 := by
    have he := congrFun h i
    simp only [spectrum] at he
    have e : 2 * stringWeight l t.1 t.2 i = 2 * stringWeight l 1 0 i := by exact_mod_cast he
    have hh := hl i
    rcases Int.units_eq_one_or (t.1 i) with ha|ha <;> simp [stringWeight, ha] at e
    · exact ⟨ha,by omega⟩
    · omega
  exact Prod.ext (funext fun i ↦ (eq i).1) (funext fun i ↦ (eq i).2)

include hl in
theorem missing (i : Fin r) (t) : spectrum l t i ≠ spectrum l (1,0) i - 4 := by
  intro he
  unfold spectrum at he
  have e : 2 * stringWeight l t.1 t.2 i = 2 * stringWeight l 1 0 i - 4 := by exact_mod_cast he
  have hh := hl i
  rcases Int.units_eq_one_or (t.1 i) with ha|ha <;> simp [stringWeight,ha] at e <;> omega

end PlaneRotation
open Module Representation ClassicalFPP.SpinClifford
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct Classical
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


namespace PlaneFibre

variable (J : PlaneFibre l u F e θ δ b H c d)

theorem initial_ne_zero (U : EvenRow l u) (ht : U.HasTorus H)
    (hs : Function.Surjective (TensorProduct.lift b)) (hq : θ * θ = -1)
    (hl : ∀ i, 2 ≤ l i) {Y : Type} [AddCommGroup Y] [Module ℂ Y] [Nontrivial Y]
    (p₀ : letI := c; letI := d; Y →ₗ[ℂ] Hom ℂ B M L) (hi : Function.Injective p₀) :
    J.pr 1 0 ≠ 0 := by
  let _ := c
  let _ := d
  let D := J.on_copies U ht hs p₀ hi
  obtain ⟨m,hm⟩ := exists_ne (0 : Y)
  obtain ⟨x,_,hx⟩ := D.highest_detects hq hl hm
  change J.pr 1 0 (p₀ m (b u x)) ≠ 0 at hx
  exact fun h ↦ hx (by rw [h,LinearMap.zero_apply])

end PlaneFibre
#print axioms PlaneRotation.unique
#print axioms PlaneRotation.missing
#print axioms PlaneFibre.initial_ne_zero
end ClassicalFPP.SectionSeven
