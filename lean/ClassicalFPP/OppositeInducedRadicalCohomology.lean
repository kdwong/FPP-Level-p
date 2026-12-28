import ClassicalFPP.AbsoluteFreeCohomology
import ClassicalFPP.OppositeInducedCompactFreeness

noncomputable section

open ClassicalFPP.LieCochain Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "𝔤" => ℂ ⊗[ℝ] g₀

/-- The compact positive nilradical has dimension equal to the degree of
normalized cohomological induction. -/
theorem compactRadical_finrank_eq_degree :
    Module.finrank ℂ (P.k.comap Q.u.incl) = Q.degree := by
  let e : (P.k.comap Q.u.incl) ≃ₗ[ℂ] (Q.u ⊓ P.k : LieSubalgebra ℂ 𝔤) :=
    { toFun := fun x ↦ ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact e.finrank_eq

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The compact positive nilradical has vanishing cohomology below its top
degree on the normalized opposite induced coefficient. -/
theorem normalizedOppositeInduced_compactRadical_cochains_exact
    (Z : Representations.{max g v} Q.leviPair) :
    let N := P.k.comap Q.u.incl
    let M := Q.oppositeInducedPair (Q.normalizedLevi Z)
    let ρ := M.action.toLinearMap.comp (Q.u.incl.comp N.incl).toLinearMap
    let b := (LieAlgebra.ad ℂ N).toLinearMap
    (∀ n : ℕ, n + 1 < Q.degree →
      Function.Exact (differential ρ b n) (differential ρ b (n + 1))) ∧
    (0 < Q.degree → Function.Injective (differential ρ b 0)) := by
  intro N M ρ b
  let V := compactLieInducedModule Q.oppositeParabolic (Q.inflateOpposite (Q.normalizedLevi Z)).action
  let _ : Module (U 𝔤) M.V := (inferInstance : Module (U 𝔤) V)
  let _ : IsScalarTower ℂ (U 𝔤) M.V := (inferInstance : IsScalarTower ℂ (U 𝔤) V)
  let φ := (Umap Q.u.incl).comp (Umap N.incl)
  let _ : Module (U N) M.V := Module.compHom M.V φ.toRingHom
  let _ : IsScalarTower ℂ (U N) M.V := IsScalarTower.of_algebraMap_smul (by
    intro c w
    change φ (algebraMap ℂ (U N) c) • w = c • w
    rw [AlgHom.commutes, algebraMap_smul])
  let _ : Module.Free (U N) M.V := Q.normalizedOppositeInduced_free_over_compactRadical Z
  let ι := (UniversalEnvelopingAlgebra.ι ℂ : N →ₗ⁅ℂ⁆ U N)
  have hρ : ρ = (Algebra.lsmul ℂ ℂ M.V).toLinearMap.comp ι.toLinearMap := by
    ext x w
    change UniversalEnvelopingAlgebra.ι ℂ (Q.u.incl (N.incl x)) • w =
      Umap Q.u.incl (Umap N.incl (ι x)) • w
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, TauCeti.UniversalEnvelopingAlgebra.map_ι]
  rw [hρ, ← Q.compactRadical_finrank_eq_degree]
  exact ⟨absoluteCochain_exact_of_free Q.compactRadical_ad_trace_eq_zero,
    absoluteCochain_zero_injective_of_free Q.compactRadical_ad_trace_eq_zero⟩

end ClassicalFPP.ProperThetaStableParabolic
