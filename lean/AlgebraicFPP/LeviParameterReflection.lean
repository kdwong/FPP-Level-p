import SharedGK.Modules.Basic
import AlgebraicFPP.LeviCorootInclusion
import ClassicalFPP.ParabolicLeviParameter
import ClassicalFPP.LeviChamberHalfSum

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open Langlands.RootData
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ProperThetaStableParabolic

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

attribute [local instance] leviDerivedCartan_isCartan leviDerived_isKilling
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "D" => Q.leviDerived
local notation "hD" => Q.leviDerivedCartan
local notation "C₀" => Q.leviDerivedPositiveCartan
local notation "pr" => Q.leviDerivedCartanProjection
local notation "inc" => Q.leviDerivedCartanInclusion

local notation "S" => Q.leviDerivedPositiveCartan.rootSystem
local notation "R" => Q.C.rootSystem
local notation "V" => Module.Dual ℂ Q.C.h

open private BottomLayerCartan.rhoU_coroot_eq_zero from ClassicalFPP.LeviChamberHalfSum

private theorem restrict_shifted {U₀ W E : Type u}
    [AddCommGroup U₀] [Module ℂ U₀] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup E] [Module ℂ E] (i : W →ₗ[ℂ] U₀) (z : E →ₗ[ℂ] U₀)
    (ξ ρ α : Module.Dual ℂ U₀) (β : Module.Dual ℂ W) (a b : ℂ)
    (ha : b = a) (hi : ∀ x, α (i x) = β x) (hz : ∀ x, α (z x) = 0) :
    ((ξ - a • α - ρ).comp i = (ξ - ρ).comp i - b • β) ∧
      (ξ - a • α).comp z = ξ.comp z := by
  constructor
  · ext x
    simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.smul_apply,hi,ha]
    exact sub_right_comm _ _ _
  · ext x
    simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.smul_apply,hz,
      smul_zero,sub_zero]

/-- Each simple reflection of the derived Levi is induced by an ambient
reflection, also after subtracting the radical half sum. -/
theorem shifted_levi_reflection (β : Q.leviDerivedCartan.root) (ξ : V) :
    let α := (Q.leviDerivedRootEquiv β).val
    (((R).reflection α ξ - Q.rhoU).comp (inc).toLinearMap =
        (S).reflection β ((ξ - Q.rhoU).comp (inc).toLinearMap)) ∧
      ((R).reflection α ξ).comp Q.leviCenterCartanInclusion =
        ξ.comp Q.leviCenterCartanInclusion := by
  intro α
  have hz : α.1 Q.grading = 0 := (Q.leviDerivedRootEquiv β).property
  have hρ : Q.rhoU ((R).coroot α) = 0 := BottomLayerCartan.rhoU_coroot_eq_zero (Q := Q) α (by rw [hz]; rfl)
  have he (t : Q.C.h) : (R).root α t = (S).root β (pr t) :=
    LinearMap.congr_fun (Q.leviDerivedRootEquiv_weight β) t
  have hcor : (S).coroot' β ((ξ - Q.rhoU).comp (inc).toLinearMap) =
      (R).coroot' α ξ := by
    change (ξ - Q.rhoU) (inc (IsKilling.coroot β.1)) = ξ ((R).coroot α)
    rw [Q.leviDerived_coroot_inclusion]
    change ξ ((R).coroot α) - Q.rhoU ((R).coroot α) = _
    rw [hρ,sub_zero]
  refine restrict_shifted (inc).toLinearMap Q.leviCenterCartanInclusion
    ξ Q.rhoU ((R).root α) ((S).root β) _ _ hcor ?_ ?_
  · intro x
    exact (he (inc x)).trans (congrArg ((S).root β) (Q.leviDerivedCartanProjection_incl x))
  · intro z
    have hpr : pr (Q.leviCenterCartanInclusion z) = 0 := by
      apply Subtype.ext
      exact Q.leviDerivedProjection_center z
    exact (he _).trans ((congrArg ((S).root β) hpr).trans (map_zero _))

end ClassicalFPP.ProperThetaStableParabolic
