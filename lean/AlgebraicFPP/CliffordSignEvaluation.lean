import ClassicalFPP.SectionSevenSignFibre
import ClassicalFPP.SectionSevenRestriction

/-! Evaluation at the identity for a one-dimensional inducing representation.
The coefficient of a compact intertwiner is a spinor of the prescribed sign. -/

noncomputable section
open scoped Classical TensorProduct
open Module
set_option autoImplicit false
set_option maxHeartbeats 540000

namespace ClassicalFPP.SectionSeven

variable {c d : ℕ} {X Y W : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]

open Representation
variable {A M Z K : Type} [Group K] [AddCommGroup A] [Module ℂ A]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup Z] [Module ℂ Z]
    {α : Representation ℂ K A} {μ : Representation ℂ K M} {ρ : Representation ℂ K Z}
    {β : Representation ℂ (Signs c) W}

namespace Restriction
variable (C : Restriction α ρ)

def scalarFibre (f : Dual ℂ C.F) : μ.IntertwiningMap ρ →ₗ[ℂ] Dual ℂ M where
  toFun m := C.fibre m f
  map_add' m n := by
    apply LinearMap.ext
    intro u
    change f (C.ev (m u + n u)) = f (C.ev (m u)) + f (C.ev (n u))
    rw [map_add, map_add]
  map_smul' a m := by
    apply LinearMap.ext
    intro u
    change f (C.ev (a • m u)) = a • f (C.ev (m u))
    rw [map_smul, map_smul]

theorem sign_fibre (g : Signs c → K) (χ : Signs c →* ℤˣ)
    (a : Dual ℂ M →ₗ[ℂ] W) (ha : Function.Injective a)
    (hg : ∀ s f, β s (a f) = a (f.comp (μ (g s))))
    (hf : ∀ s u, C.ev (ρ (g s) u) = ((χ s).val : ℂ) • C.ev u)
    (f : Dual ℂ C.F) (hi : Function.Injective f) :
    ∃ B : SignFibre β (μ.IntertwiningMap ρ),
      ∀ m, B.coefficient m = 0 → ∀ l, C.fibre m l = 0 := by
  have h (s : Signs c) (m : μ.IntertwiningMap ρ) :
      β s (a (C.fibre m f)) = ((χ s).val : ℂ) • a (C.fibre m f) := by
    rw [hg, ← map_smul]
    apply congrArg a
    apply LinearMap.ext
    intro u
    change f (C.ev (m (μ (g s) u))) = ((χ s).val : ℂ) • f (C.ev (m u))
    rw [m.isIntertwining _ _ (g s) u, hf, map_smul]
  refine ⟨⟨χ,a.comp (C.scalarFibre f),h⟩,?_⟩
  intro m hm l
  have h₀ : C.fibre m f = 0 := ha (hm.trans (map_zero a).symm)
  apply LinearMap.ext
  intro u
  have hz : C.ev (m u) = 0 := hi ((LinearMap.congr_fun h₀ u).trans (map_zero f).symm)
  change l (C.ev (m u)) = 0
  rw [hz, map_zero]

theorem scalar_multiplicity [FiniteDimensional ℂ W] (hβ : AxisSpin d β)
    (g : Signs c → K) (χ : Signs c →* ℤˣ)
    (a : Dual ℂ M →ₗ[ℂ] W) (ha : Function.Injective a)
    (hg : ∀ s f, β s (a f) = a (f.comp (μ (g s))))
    (hf : ∀ s u, C.ev (ρ (g s) u) = ((χ s).val : ℂ) • C.ev u)
    (f : Dual ℂ C.F) (hi : Function.Injective f)
    (m : μ.IntertwiningMap ρ) (hm : m ≠ 0) :
    finrank ℂ (μ.IntertwiningMap ρ) = 1 := by
  obtain ⟨B,hB⟩ := C.sign_fibre g χ a ha hg hf f hi
  letI : Nontrivial (μ.IntertwiningMap ρ) := ⟨m,0,hm⟩
  apply B.multiplicity_one hβ
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro l hl
  by_contra hn
  obtain ⟨v,hv⟩ := C.fibre_nonzero l hn
  exact hv (hB l hl v)

end Restriction
end ClassicalFPP.SectionSeven
