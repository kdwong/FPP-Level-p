import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRotationSpectrum
import AlgebraicFPP.PlaneExtremalDual

/-! A highest functional on the initial oriented fibre of the inducing Levi. -/
noncomputable section
open Module Representation ClassicalFPP.SpinClifford
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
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


open LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace PlaneFibre
open PlaneRotation

variable [FiniteDimensional ℂ R] (J : PlaneFibre l u F e θ δ b H c d)
  {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (C : PositiveCartan g) (p : LieSubalgebra ℂ g) (hh : C.h ≤ p)
  (hn : positiveRootSubalgebra C.h C.positiveElement ≤ p)

theorem functional (U : EvenRow l u) (ht : U.HasTorus H)
    (hs : Function.Surjective (TensorProduct.lift b)) (hq : θ * θ = -1)
    (hl : ∀ i, 2 ≤ l i) {Y : Type} [AddCommGroup Y] [Module ℂ Y] [Nontrivial Y]
    (p₀ : letI := c; letI := d; Y →ₗ[ℂ] Hom ℂ B M L) (hi : Function.Injective p₀)
    (D : p →ₗ⁅ℂ⁆ End ℂ L) (k : Fin r → C.h)
    (hk : ∀ i, rowAction d (J.rotation i) = D (LieSubalgebra.inclusion hh (k i)))
    (hr : Oriented C p D k) :
    ∃ η : Dual ℂ C.h, ∃ f : Dual ℂ L, f ≠ 0 ∧
        (∀ z v, f (D (LieSubalgebra.inclusion hh z) v) = η z * f v) ∧
        ∀ z v, f (D (LieSubalgebra.inclusion hn z) v) = 0 := by
  let T := fun i ↦ rowAction d (J.rotation i)
  let π := fun t : (Fin r → ℤˣ) × (Fin r → ℕ) ↦ J.pr t.1 t.2
  have hsep : ∀ x, (∀ t, π t x = 0) → x = 0 :=
    fun x hx ↦ J.separate x fun a n ↦ hx (a,n)
  have hp : ∀ t i x, π t (T i x) = spectrum l t i • π t x :=
    fun t i ↦ J.weight i t.1 t.2
  have hne := J.initial_ne_zero U ht hs hq hl p₀ hi
  obtain ⟨hd,hw⟩ := finite_nontrivial T π (spectrum l) (orbit d J.rotation)
    hsep hp (1,0) (PlaneRotation.unique l hl) hne
  exact PlaneRotation.functional C p hh hn D k T hk hr (spectrum l (1,0)) hd hw
    fun _ hf Y i h ↦ vanishes T π (spectrum l) (orbit d J.rotation) hsep hp hf Y i 4 h
      (missing l hl i)

#print axioms functional
end PlaneFibre
end ClassicalFPP.SectionSeven
