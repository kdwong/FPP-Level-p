import SharedGK.Modules.Basic
import ClassicalFPP.CompactCorootBracket
import ClassicalFPP.ParabolicLeviDerivedCartan

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ProperThetaStableParabolic

universe a g
variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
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

open private liesOn_ambientCartan from ClassicalFPP.ParabolicLeviDerivedCartan

theorem leviDerived_rootSpace_inclusion
    {α : Q.C.h → ℂ} {β : Q.leviDerivedCartan → ℂ} (h : ∀ t, α t = β (pr t))
    {v : Q.leviDerived} (hv : v ∈ rootSpace (hD) β) :
    (v.val : 𝔤) ∈ rootSpace Q.C.h α := by
  refine weightSpace_le_genWeightSpace (𝔤) α ((mem_weightSpace α _).mpr ?_)
  intro t
  change ⁅(t : 𝔤),(v.val : 𝔤)⁆ = α t • (v.val : 𝔤)
  rw [liesOn_ambientCartan Q,h t]
  exact congrArg (fun u : D ↦ (u.val : 𝔤))
    (IsKilling.lie_eq_smul_of_mem_rootSpace hv (pr t))

/-- A Levi coroot has the same normalization in the ambient Cartan. -/
theorem leviDerived_coroot_inclusion (β : Q.leviDerivedCartan.root) :
    inc (IsKilling.coroot β.1) =
      IsKilling.coroot (Q.leviDerivedRootEquiv β).val.1 := by
  let α := (Q.leviDerivedRootEquiv β).val
  have he (t : Q.C.h) : α.1 t = β.1 (pr t) :=
    LinearMap.congr_fun (Q.leviDerivedRootEquiv_weight β) t
  apply IsKilling.eq_coroot_of_mem_corootSpace_of_two
  · apply (mem_corootSpace α.1).mpr
    obtain ⟨x,y,hxy⟩ := canonicalCoroot_bracket (hD) β
    apply Submodule.subset_span
    refine ⟨(x.val.val : 𝔤),Q.leviDerived_rootSpace_inclusion he x.property,
      (y.val.val : 𝔤),Q.leviDerived_rootSpace_inclusion
        (fun t ↦ congrArg Neg.neg (he t)) y.property,?_⟩
    exact congrArg (fun u : D ↦ (u.val : 𝔤)) hxy
  · change α.1 (inc (IsKilling.coroot β.1)) = _
    rw [he, Q.leviDerivedCartanProjection_incl]
    exact IsKilling.root_apply_coroot ((hD).isNonZero_coe_root β)

end ClassicalFPP.ProperThetaStableParabolic
