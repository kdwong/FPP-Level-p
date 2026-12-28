import ClassicalFPP.AbsoluteHomCohomology
import ClassicalFPP.CompactParabolicCochains
import ClassicalFPP.OppositeInducedRadicalCohomology

noncomputable section

open ClassicalFPP.LieCochain Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "𝔤" => ℂ ⊗[ℝ] g₀

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every transverse exterior coefficient in the compact-parabolic filtration
has vanishing ordinary nilradical cohomology below the induction degree. -/
theorem normalizedOppositeInduced_compactMixed_cochains_exact
    (Z : Representations.{u} Q.leviPair) (c : ℕ) :
    let N := P.k.comap Q.u.incl
    let L := Q.q.comap P.k.incl
    let M := Q.oppositeInducedPair (Q.normalizedLevi Z)
    let α := mixedQuotientCochainAction L Q.compactRadicalInParabolic (M.action.comp P.k.incl) c
    let b := (LieAlgebra.ad ℂ N).toLinearMap
    (∀ n : ℕ, n + 1 < Q.degree →
      Function.Exact (differential α.toLinearMap b n) (differential α.toLinearMap b (n + 1))) ∧
    (0 < Q.degree → Function.Injective (differential α.toLinearMap b 0)) := by
  intro N L M α b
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
  let T := P.k ⧸ L.toSubmodule
  let _ : FiniteDimensional ℂ (⋀[ℂ]^c T) :=
    Module.Finite.of_basis ((Module.finBasis ℂ T).exteriorPower c)
  let τ := (relativeExteriorAction L c).comp Q.compactRadicalInParabolic
  have hα (x : N) (f : (⋀[ℂ]^c T) →ₗ[ℂ] M.V) (w : ⋀[ℂ]^c T) :
      α x f w = (UniversalEnvelopingAlgebra.ι ℂ x) • f w - f (τ x w) := by
    change M.action (Q.u.incl (N.incl x)) (f w) - f (τ x w) = _
    congr 1
    change UniversalEnvelopingAlgebra.ι ℂ (Q.u.incl (N.incl x)) • f w =
      φ (UniversalEnvelopingAlgebra.ι ℂ x) • f w
    simp only [φ, AlgHom.comp_apply, TauCeti.UniversalEnvelopingAlgebra.map_ι]
  simpa only [Q.compactRadical_finrank_eq_degree] using
    absoluteHomCochains_exact_of_free Q.compactRadical_ad_trace_eq_zero τ α hα

end ClassicalFPP.ProperThetaStableParabolic
