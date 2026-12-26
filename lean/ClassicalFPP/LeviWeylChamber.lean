import ClassicalFPP.LeviChamberHalfSum
import ClassicalFPP.DominantCharacter

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

namespace ClassicalFPP.BottomLayerCartan

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "Φ" => Q.C.h.root
local notation "R" => Q.C.rootSystem
local notation "W" => Module.Dual ℂ Q.C.h
local notation "σ" => C.thetaRootPairingAut

private theorem theta_smul_reflection (α : Φ) (w : W) :
    (σ) • ((R).reflection α w) = (R).reflection (C.thetaRootPerm α) ((σ) • w) := by
  rw [RootPairing.reflection_apply, RootPairing.reflection_apply]
  apply LinearMap.ext
  intro H
  change (w - w ((R).coroot α) • (R).root α) (C.thetaCartan H) =
    (w.comp C.thetaCartan -
      w (C.thetaCartan ((R).coroot (C.thetaRootPerm α))) • (R).root (C.thetaRootPerm α)) H
  rw [← C.thetaCartan_coroot, C.thetaCartan_involutive, C.thetaRootPerm_weight]
  rfl

private theorem theta_conj_reflection (α : Φ) :
    (σ) * RootPairing.Equiv.reflection (R) α * (σ)⁻¹ =
      RootPairing.Equiv.reflection (R) (C.thetaRootPerm α) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply (RootPairing.Equiv.weightHom_injective (R))
  apply LinearEquiv.ext
  intro w
  change ((σ) * RootPairing.Equiv.reflection (R) α) • w =
    (RootPairing.Equiv.reflection (R) (C.thetaRootPerm α) * (σ)) • w
  rw [mul_smul, mul_smul, RootPairing.Equiv.reflection_smul, RootPairing.Equiv.reflection_smul]
  exact C.theta_smul_reflection α w

/-- The Cartan involution normalizes the full Weyl group. -/
theorem theta_conj_mem_weyl (g : (R).weylGroup) :
    (σ) * g.val * (σ)⁻¹ ∈ (R).weylGroup := by
  obtain ⟨g, hg⟩ := g
  induction hg using RootPairing.weylGroup.induction with
  | mem α =>
    rw [C.theta_conj_reflection]
    exact (R).reflection_mem_weylGroup (C.thetaRootPerm α)
  | one => simp
  | mul x y hx hy ihx ihy =>
    have hh := (R).weylGroup.mul_mem ihx ihy
    convert hh using 1
    group

private theorem coroot_eval_weyl (g : (R).weylGroup) (α : Φ) (w : W) :
    (g • w) ((R).coroot ((R).weylGroupToPerm g α)) = w ((R).coroot α) := by
  have ht := LinearMap.congr_fun
    (g.val.toHom.weight_coweight_transpose_apply (R) (R) ((R).coroot ((R).weylGroupToPerm g α))) w
  change (g • w) ((R).coroot ((R).weylGroupToPerm g α)) =
    w (g.val.toHom.coweightMap ((R).coroot (g.val.indexEquiv α))) at ht
  rw [g.val.toHom.coroot_coweightMap_apply (R) (R), Equiv.symm_apply_apply] at ht
  exact ht

set_option maxHeartbeats 1000000 in
/-- On a regular weight fixed by the Cartan involution, the dominant
Weyl translate can be attained by an element commuting with the involution. -/
theorem exists_theta_commuting_weyl_of_regular (w : W)
    (hfix : (σ) • w = w) (hreal : ∀ α : Φ, (w ((R).coroot α)).im = 0)
    (hreg : ∀ α : Φ, (w ((R).coroot α)).re ≠ 0) :
    ∃ g : (R).weylGroup, Commute (σ) g.val ∧
      ∀ α ∈ Q.C.simpleRoots, 0 < ((g • w) ((R).coroot α)).re := by
  let q := Module.Dual.eval ℂ Q.C.h Q.C.positiveElement
  obtain ⟨g, hg⟩ := exists_weyl_of_real_coroots (R) Q.C.rootBase w q
    (fun α hα ↦ (Q.C.rootBase_isPos_iff α).mp (Q.C.rootBase.isPos_of_mem_support hα)) hreal
  have hstrict (α : Φ) (hα : α ∈ Q.C.simpleRoots) : 0 < ((g • w) ((R).coroot α)).re := by
    have he := coroot_eval_weyl (Q := Q) g (((R).weylGroupToPerm g).symm α) w
    rw [Equiv.apply_symm_apply] at he
    exact lt_of_le_of_ne (hg α hα) (fun hz ↦ hreg _ (by rw [← he, ← hz]))
  let gθ : (R).weylGroup := ⟨(σ) * g.val * (σ)⁻¹, C.theta_conj_mem_weyl g⟩
  have hθ : gθ • w = (σ) • (g • w) := by
    change ((σ) * g.val * (σ)⁻¹) • w = (σ) • (g.val • w)
    rw [mul_smul, mul_smul, inv_smul_eq_iff.mpr hfix.symm]
  have hgθ (α : Φ) (hα : α ∈ Q.C.simpleRoots) :
      0 ≤ ((gθ • w) ((R).coroot α)).re := by
    rw [hθ]
    change 0 ≤ ((g • w) (C.thetaCartan ((R).coroot α))).re
    rw [C.thetaCartan_coroot]
    exact pairing_nonneg_of_positive (R) Q.C.rootBase hg
      ((C.thetaRootPerm_isPos_iff α).mpr (Q.C.rootBase.isPos_of_mem_support hα))
  let v := gθ * g⁻¹
  have hv : v • (g • w) = gθ • w := by
    change (gθ * g⁻¹) • (g • w) = gθ • w
    rw [mul_smul, inv_smul_smul]
  have hv1 := weyl_eq_one_of_strictly_dominant_translate (R) Q.C.rootBase hstrict v
    (by
      intro α hα
      change 0 ≤ ((v • (g • w)) ((R).coroot α)).re
      rw [hv]
      exact hgθ α hα)
  have hge : gθ = g := by
    change gθ * g⁻¹ = 1 at hv1
    exact mul_inv_eq_one.mp hv1
  have he := congrArg Subtype.val hge
  change (σ) * g.val * (σ)⁻¹ = g.val at he
  exact ⟨g, mul_inv_eq_iff_eq_mul.mp he, hstrict⟩

set_option maxHeartbeats 1000000 in
/-- The dominant representative of a Cartan-involution-fixed Weyl orbit
is fixed by the Cartan involution, including on the chamber walls. -/
theorem exists_theta_fixed_dominant_translate (w : W)
    (hfix : (σ) • w = w) (hreal : ∀ α : Φ, (w ((R).coroot α)).im = 0) :
    ∃ g : (R).weylGroup, (σ) • (g • w) = g • w ∧
      ∀ α ∈ Q.C.simpleRoots, 0 ≤ ((g • w) ((R).coroot α)).re := by
  let q := Module.Dual.eval ℂ Q.C.h Q.C.positiveElement
  obtain ⟨g, hg⟩ := exists_weyl_of_real_coroots (R) Q.C.rootBase w q
    (fun α hα ↦ (Q.C.rootBase_isPos_iff α).mp (Q.C.rootBase.isPos_of_mem_support hα)) hreal
  let gθ : (R).weylGroup := ⟨(σ) * g.val * (σ)⁻¹, C.theta_conj_mem_weyl g⟩
  have hθ : gθ • w = (σ) • (g • w) := by
    change ((σ) * g.val * (σ)⁻¹) • w = (σ) • (g.val • w)
    rw [mul_smul, mul_smul, inv_smul_eq_iff.mpr hfix.symm]
  have hgθ (α : Φ) (hα : α ∈ Q.C.simpleRoots) :
      0 ≤ ((gθ • w) ((R).coroot α)).re := by
    rw [hθ]
    change 0 ≤ ((g • w) (C.thetaCartan ((R).coroot α))).re
    rw [C.thetaCartan_coroot]
    exact pairing_nonneg_of_positive (R) Q.C.rootBase hg
      ((C.thetaRootPerm_isPos_iff α).mpr (Q.C.rootBase.isPos_of_mem_support hα))
  let v := gθ * g⁻¹
  have hv : v • (g • w) = gθ • w := by
    change (gθ * g⁻¹) • (g • w) = gθ • w
    rw [mul_smul, inv_smul_smul]
  have h := eq_of_weyl_of_dominant (R) Q.C.rootBase hg (fun α _ ↦ ?_) hgθ v hv
  · exact ⟨g, hθ.symm.trans h.symm, hg⟩
  · have he := coroot_eval_weyl (Q := Q) g (((R).weylGroupToPerm g).symm α) w
    rw [Equiv.apply_symm_apply] at he
    change ((g • w) ((R).coroot α)).im = 0
    rw [he, hreal]

end ClassicalFPP.BottomLayerCartan
