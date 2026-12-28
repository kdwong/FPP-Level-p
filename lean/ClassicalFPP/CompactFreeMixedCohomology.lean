import ClassicalFPP.CompactMixedCochainInvariants
import ClassicalFPP.AbsoluteHomCohomology

noncomputable section

open ClassicalFPP.LieCochain ClassicalFPP.RationalComodule Langlands.RealCoveringGroups WithConv
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "N" => P.k.comap Q.u.incl
local notation "U" => UniversalEnvelopingAlgebra ℂ (P.k.comap Q.u.incl)
local notation "L" => Q.q.comap P.k.incl

/-- The canonical compact nilradical enveloping action of a compact pair coefficient. -/
abbrev compactRadicalEnvelopingAction (Y : Representations.{u} (Q.compactLieAtLeviGroup hC)) :
    U →ₐ[ℂ] Module.End ℂ Y.V :=
  UniversalEnvelopingAlgebra.lift ℂ (Y.action.comp Q.compactRadicalCompactIncl)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every compact pair coefficient free over the compact nilradical has vanishing
mixed cohomology below the induction degree. -/
theorem compactMixed_cochains_exact_of_free
    (Y : Representations.{u} (Q.compactLieAtLeviGroup hC))
    (hfree : letI := Module.compHom Y.V (Q.compactRadicalEnvelopingAction hC Y).toRingHom
      Module.Free U Y.V) (r : ℕ) :
    let α := mixedQuotientCochainAction (L) Q.compactRadicalInParabolic Y.action r
    let b := (LieAlgebra.ad ℂ (P.k.comap Q.u.incl)).toLinearMap
    (∀ n : ℕ, n + 1 < Q.degree →
      Function.Exact (differential α.toLinearMap b n) (differential α.toLinearMap b (n + 1))) ∧
    (0 < Q.degree → Function.Injective (differential α.toLinearMap b 0)) := by
  intro α b
  let σ := Q.compactRadicalEnvelopingAction hC Y
  let aσ : Module U Y.V := Module.compHom _ σ.toRingHom
  let _ : SMul U Y.V := aσ.toSMul
  let _ : MulAction U Y.V := aσ.toMulAction
  let _ : Module U Y.V := aσ
  let _ : IsScalarTower ℂ U Y.V :=
    IsScalarTower.of_algebraMap_smul (R := ℂ) (A := U) (M := Y.V) (by
      intro a v
      change σ (algebraMap ℂ U a) v = a • v
      rw [AlgHom.commutes]
      rfl)
  let _ : Module.Free U Y.V := hfree
  let T := P.k ⧸ (L).toSubmodule
  let _ : FiniteDimensional ℂ (⋀[ℂ]^r T) :=
    Module.Finite.of_basis ((Module.finBasis ℂ T).exteriorPower r)
  let τ := (relativeExteriorAction (L) r).comp Q.compactRadicalInParabolic
  have hσ (x : N) : σ (UniversalEnvelopingAlgebra.ι ℂ x) = Y.action (Q.compactRadicalCompactIncl x) :=
    UniversalEnvelopingAlgebra.lift_ι_apply ℂ (Y.action.comp Q.compactRadicalCompactIncl) x
  have hα (x : N) (f : (⋀[ℂ]^r T) →ₗ[ℂ] Y.V) (w : ⋀[ℂ]^r T) :
      α x f w = (UniversalEnvelopingAlgebra.ι ℂ x) • f w - f (τ x w) := by
    change Y.action (Q.compactRadicalCompactIncl x) (f w) - f (τ x w) =
      σ (UniversalEnvelopingAlgebra.ι ℂ x) (f w) - f (τ x w)
    rw [hσ]
  simpa only [Q.compactRadical_finrank_eq_degree] using
    absoluteHomCochains_exact_of_free Q.compactRadical_ad_trace_eq_zero τ α hα

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Invariant mixed cocycles with a free compact pair coefficient have invariant primitives. -/
theorem compactMixed_invariant_primitive_of_free
    (Y : Representations.{u} (Q.compactLieAtLeviGroup hC))
    (hfree : letI := Module.compHom Y.V (Q.compactRadicalEnvelopingAction hC Y).toRingHom
      Module.Free U Y.V)
    (integral : WithConv (B →ₗ[ℂ] ℂ)) (hIntegral : CompactHecke.IsLeftIntegral integral)
    (h₁ : integral (1 : B) = 1) (r n : ℕ) (hn : n + 1 < Q.degree) :
    let α := mixedQuotientCochainAction (L) Q.compactRadicalInParabolic Y.action r
    let b := (LieAlgebra.ad ℂ (P.k.comap Q.u.incl)).toLinearMap
    ∀ f : Cochain N ((⋀[ℂ]^r (P.k ⧸ (L).toSubmodule)) →ₗ[ℂ] Y.V) (n + 1),
      (Q.compactMixedLieCochainComodule hC hB Y r (n + 1)).coact f = f ⊗ₜ[ℂ] (1 : B) →
      differential α.toLinearMap b (n + 1) f = 0 →
      ∃ g : Cochain N ((⋀[ℂ]^r (P.k ⧸ (L).toSubmodule)) →ₗ[ℂ] Y.V) n,
        (Q.compactMixedLieCochainComodule hC hB Y r n).coact g = g ⊗ₜ[ℂ] (1 : B) ∧
          differential α.toLinearMap b n g = f := by
  intro α b f hf hz
  apply CompactHecke.exists_invariant_preimage_of_mem_range
    (Q.compactMixedLieCochainComodule hC hB Y r n)
    (Q.compactMixedLieCochainComodule hC hB Y r (n + 1)) hB integral hIntegral h₁
    (differential α.toLinearMap b n) (Q.compactMixedLieCochain_differential_colinear hC hB Y r n) f hf
  exact ((Q.compactMixed_cochains_exact_of_free hC Y hfree r).1 n hn f).mp hz

end ClassicalFPP.ProperThetaStableParabolic
