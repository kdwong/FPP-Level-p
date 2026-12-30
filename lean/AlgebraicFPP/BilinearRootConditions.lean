import AlgebraicFPP.BilinearCoefficientAction

/-! Root-string equations on two commuting factors. -/
noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace BilinearCoefficient
open Matrix SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {T U : Type} [AddCommGroup T] [Module ℂ T] [AddCommGroup U] [Module ℂ U]
  {W g : Type} [AddCommGroup W] [Module ℂ W] [LieRing g] [LieAlgebra ℂ g]
local notation "L" => T →ₗ[ℂ] U →ₗ[ℂ] W
variable {n : ℕ}
local notation "M" => Matrix (Fin (n+1)) (Fin (n+1)) ℂ

/-- Matrix root conditions on one factor persist in the coefficient
of the other factor when the actions commute. -/
theorem root_conditions
    (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ W) (σ : M →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hc : ∀ X Y, Commute (ρ X) (σ Y))
    {μ ν : Fin (n+1) → ℤ} {w : W} (hw : MatrixWeightRootConditions σ μ ν w)
    {F : L} {t : T} {u : U} (hf : F t u = w)
    (hF : ∀ B : Module.End ℂ W, (∀ X y, B (ρ X y) = ρ X (B y)) →
      B w = 0 → ∀ t u, B (F t u) = 0) :
    MatrixWeightRootConditions (action T U σ) μ ν F := by
  refine ⟨fun h ↦ hw.1 (hf.symm.trans (by rw [h]; rfl)),?_,?_⟩
  · intro a
    let c := ∑ i, ((ν i - μ i : ℤ) : ℂ) * a i
    let B := σ (diagonal a) - c • (1 : Module.End ℂ W)
    have hcomm (x : g) (y : W) : B (ρ x y) = ρ x (B y) := by
      change σ (diagonal a) (ρ x y) - c • ρ x y =
        ρ x (σ (diagonal a) y - c • y)
      rw [map_sub,map_smul]
      exact congrArg (fun z ↦ z - c • ρ x y) (LinearMap.congr_fun (hc x _).symm.eq y)
    have hb : B w = 0 := sub_eq_zero.mpr (hw.2.1 a)
    ext v y
    exact sub_eq_zero.mp (hF B hcomm hb v y)
  intro i
  let x : M := single i.castSucc i.succ 1
  let k := (μ i.castSucc - μ i.succ).toNat + 1
  have hpow : ∀ v u, (σ x ^ k) (F v u) = 0 :=
    hF (σ x ^ k) (fun X y ↦ LinearMap.congr_fun ((hc X x).pow_right k).symm.eq y)
      (hw.2.2 i)
  ext v y
  exact (power_apply T U σ x k F v y).trans (hpow v y)

end BilinearCoefficient

end ClassicalFPP
