import ClassicalFPP.InfinitesimalCharacter

/-! The invariant form on the dual Cartan induced by the Killing form. -/
noncomputable section
open LieAlgebra LieModule
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.PositiveCartan
variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [IsKilling ℂ g] (C : PositiveCartan g)
local notation "W" => Module.Dual ℂ C.h
local notation "e" => IsKilling.cartanEquivDual C.h

/-- The inverse of the isomorphism from the Cartan to its dual. -/
def killingRepresentative : W ≃ₗ[ℂ] C.h := (e).symm

theorem killingRepresentative_apply (μ : W) (T : C.h) :
    killingForm ℂ g (C.killingRepresentative μ).val T.val = μ T := by
  change (e) ((e).symm μ) T = μ T
  rw [LinearEquiv.apply_symm_apply]

theorem killingRepresentative_unique (μ : W) {H : C.h}
    (h : ∀ T : C.h, killingForm ℂ g H.val T.val = μ T) :
    C.killingRepresentative μ = H := by
  apply (e).injective
  rw [killingRepresentative,LinearEquiv.apply_symm_apply]
  exact LinearMap.ext fun T ↦ (h T).symm

def dualKillingForm : LinearMap.BilinForm ℂ W :=
  (Module.Dual.eval ℂ C.h).comp C.killingRepresentative.toLinearMap

theorem dualKillingForm_apply (μ ν : W) :
    C.dualKillingForm μ ν = ν (C.killingRepresentative μ) := rfl

theorem dualKillingForm_symm : C.dualKillingForm.IsSymm := by
  constructor
  intro μ ν
  rw [C.dualKillingForm_apply,C.dualKillingForm_apply,
    ← C.killingRepresentative_apply ν,← C.killingRepresentative_apply μ]
  exact LieModule.traceForm_comm ℂ g g _ _

theorem dualKillingForm_root_ne_zero (α : C.h.root) :
    C.dualKillingForm (C.rootSystem.root α) (C.rootSystem.root α) ≠ 0 :=
  IsKilling.root_apply_cartanEquivDual_symm_ne_zero (C.h.isNonZero_coe_root α)

theorem dualKillingForm_coroot (α : C.h.root) (μ : W) :
    μ (C.rootSystem.coroot α) * C.dualKillingForm (C.rootSystem.root α) (C.rootSystem.root α) =
      2 * C.dualKillingForm (C.rootSystem.root α) μ := by
  let r := C.rootSystem.root α
  have hn : C.dualKillingForm r r ≠ 0 := C.dualKillingForm_root_ne_zero α
  change μ (2 • (C.dualKillingForm r r)⁻¹ • C.killingRepresentative r) *
    C.dualKillingForm r r = 2 * μ (C.killingRepresentative r)
  rw [map_nsmul,map_smul,smul_eq_mul,two_smul]
  field_simp
  ring

theorem dualKillingForm_reflection (α : C.h.root) (μ ν : W) :
    C.dualKillingForm (C.rootSystem.reflection α μ) (C.rootSystem.reflection α ν) =
      C.dualKillingForm μ ν := by
  let r := C.rootSystem.root α
  let H := C.rootSystem.coroot α
  rw [RootPairing.reflection_apply,RootPairing.reflection_apply]
  change C.dualKillingForm (μ - μ H • r) (ν - ν H • r) = _
  simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [C.dualKillingForm_symm.eq μ r]
  have hμ : μ H * C.dualKillingForm r r = 2 * C.dualKillingForm r μ :=
    C.dualKillingForm_coroot α μ
  have hν : ν H * C.dualKillingForm r r = 2 * C.dualKillingForm r ν :=
    C.dualKillingForm_coroot α ν
  linear_combination (ν H / 2) * hμ + (μ H / 2) * hν

/-- A positive real multiple of the dual Killing form, with the Weyl
invariance required in the definition of the bottom layer. -/
def scaledKillingForm {c : ℝ} (hc : 0 < c) : C.rootSystem.InvariantForm where
  form := (c : ℂ) • C.dualKillingForm
  symm := by
    constructor
    intro μ ν
    change (c : ℂ) * C.dualKillingForm μ ν = (c : ℂ) * C.dualKillingForm ν μ
    rw [C.dualKillingForm_symm.eq μ ν]
  ne_zero α := mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (C.dualKillingForm_root_ne_zero α)
  isOrthogonal_reflection α μ ν :=
    congrArg (fun t : ℂ ↦ (c : ℂ) * t) (C.dualKillingForm_reflection α μ ν)

end ClassicalFPP.PositiveCartan
