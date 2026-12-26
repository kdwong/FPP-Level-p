import ClassicalFPP.AbsoluteFreeCohomology
import ClassicalFPP.EnvelopingHomFree

noncomputable section

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g M W : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [Module (UniversalEnvelopingAlgebra ℂ g) M]
  [IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ g) M]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Hom coefficients into a free enveloping module have zero ordinary cohomology
below the Lie algebra dimension when the adjoint trace is zero. -/
theorem absoluteHomCochains_exact_of_free [Module.Free U M]
    (htrace : ∀ x : g, LinearMap.trace ℂ g (LieAlgebra.ad ℂ g x) = 0)
    (τ : g →ₗ⁅ℂ⁆ Module.End ℂ W) (α : g →ₗ⁅ℂ⁆ Module.End ℂ (W →ₗ[ℂ] M))
    (hα : ∀ (x : g) (f : W →ₗ[ℂ] M) (w : W),
      α x f w = (ι x) • f w - f (τ x w)) :
    let b := (LieAlgebra.ad ℂ g).toLinearMap
    (∀ n : ℕ, n + 1 < Module.finrank ℂ g →
      Function.Exact (differential α.toLinearMap b n) (differential α.toLinearMap b (n + 1))) ∧
    (0 < Module.finrank ℂ g → Function.Injective (differential α.toLinearMap b 0)) := by
  intro b
  let β := UniversalEnvelopingAlgebra.lift ℂ α
  let aβ : Module U (W →ₗ[ℂ] M) := Module.compHom _ β.toRingHom
  let _ : SMul U (W →ₗ[ℂ] M) := aβ.toSMul
  let _ : MulAction U (W →ₗ[ℂ] M) := aβ.toMulAction
  let _ : Module U (W →ₗ[ℂ] M) := aβ
  let _ : IsScalarTower ℂ U (W →ₗ[ℂ] M) :=
    IsScalarTower.of_algebraMap_smul (R := ℂ) (A := U) (M := W →ₗ[ℂ] M) (by
      intro c f
      change β (algebraMap ℂ U c) f = c • f
      rw [AlgHom.commutes]
      rfl)
  let _ : Module.Free U (W →ₗ[ℂ] M) := envelopingHom_free τ α hα
  have hρ : α.toLinearMap = (Algebra.lsmul ℂ ℂ (W →ₗ[ℂ] M)).toLinearMap.comp (ι).toLinearMap := by
    ext x f w
    change α x f w = β (ι x) f w
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rw [hρ]
  exact ⟨absoluteCochain_exact_of_free htrace, absoluteCochain_zero_injective_of_free htrace⟩

end ClassicalFPP.LieCochain
