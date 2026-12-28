import ClassicalFPP.CompactParabolicComodules
import ClassicalFPP.RationalCochainAction
import ClassicalFPP.RationalMixedCochains
import ClassicalFPP.OppositeInducedMixedCohomology
import ClassicalFPP.PairTensor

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
local notation "L" => Q.q.comap P.k.incl
private abbrev compactTransverseSpace := P.k ⧸ (Q.q.comap P.k.incl).toSubmodule
local notation "T" => compactTransverseSpace Q

local instance compactMixedExteriorFinite (r : ℕ) : FiniteDimensional ℂ (⋀[ℂ]^r T) :=
  Module.Finite.of_basis ((Module.finBasis ℂ T).exteriorPower r)

/-- Rational compact Levi cochains with an arbitrary rational coefficient. -/
abbrev compactMixedCochainCoaction {V : Type u} [AddCommGroup V] [Module ℂ V]
    (cV : TauCeti.Comodule ℂ B V) (r a : ℕ) :
    TauCeti.Comodule ℂ B (Cochain N ((⋀[ℂ]^r T) →ₗ[ℂ] V) a) :=
  cochainComodule (Q.compactRadicalComodule hC hB)
    (homComodule (exteriorPowerComodule (Q.compactParabolicQuotientComodule hC hB) r)
      cV hB) hB a

/-- Mixed cochains of a coefficient for the compact Lie algebra and compact Levi group. -/
abbrev compactMixedLieCochainComodule (Y : Representations.{u} (Q.compactLieAtLeviGroup hC)) (r a : ℕ) :=
  Q.compactMixedCochainCoaction hC hB Y.coaction r a

/-- Mixed cochains of a coefficient for the ambient Lie algebra and compact Levi group. -/
abbrev compactMixedCochainComodule (Y : Representations.{u} Q.ambientPair) (r a : ℕ) :=
  Q.compactMixedCochainCoaction hC hB Y.coaction r a

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem compactMixed_differential_colinear {V : Type u} [AddCommGroup V] [Module ℂ V]
    (cV : TauCeti.Comodule ℂ B V) (ρ : P.k →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hρ : ∀ (p : B →ₐ[ℂ] ℂ) (x : P.k) (v : V),
      atPoint p cV (ρ x v) = ρ (atPoint p (Q.compactLieAtLeviGroup hC).adjoint x) (atPoint p cV v))
    (r a : ℕ) :
    let α := mixedQuotientCochainAction (L) Q.compactRadicalInParabolic ρ r
    let b := (LieAlgebra.ad ℂ (P.k.comap Q.u.incl)).toLinearMap
    ((differential α.toLinearMap b a).rTensor B).comp
        (Q.compactMixedCochainCoaction hC hB cV r a).coact =
      (Q.compactMixedCochainCoaction hC hB cV r (a + 1)).coact.comp (differential α.toLinearMap b a) := by
  intro α b
  let dK := (Q.compactLieAtLeviGroup hC).adjoint
  let dN := Q.compactRadicalComodule hC hB
  let dT := Q.compactParabolicQuotientComodule hC hB
  have hK := Q.compactLieAtLeviGroup_preservesBracket hC
  have hN : EnvelopingCoaction.PreservesBracket dN :=
    EnvelopingCoaction.preservesBracket_of_injective dN dK hK Q.compactRadicalCompactIncl
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : P.k ↦ (z : ℂ ⊗[ℝ] g₀)) h)))
      (Q.compactRadicalComodule_inclusion hC hB)
  have hb (p : B →ₐ[ℂ] ℂ) (x y : P.k) :
      atPoint p dK ⁅x, y⁆ = ⁅atPoint p dK x, atPoint p dK y⁆ := by
    simpa only [atPointLieEquiv_apply] using (atPointLieEquiv p dK hK).map_lie x y
  apply cochainComodule_differential_colinear dN
    (homComodule (exteriorPowerComodule dT r) cV hB) hB α.toLinearMap b
    (fun x y ↦ (lie_skew y x).symm) ?_ ?_ a
  · intro p x y
    change atPoint p.ofConv dN ⁅x, y⁆ = ⁅atPoint p.ofConv dN x, atPoint p.ofConv dN y⁆
    simpa only [atPointLieEquiv_apply] using (atPointLieEquiv p.ofConv dN hN).map_lie x y
  · exact mixedQuotientCochainAction_atPoint_covariant (L) Q.compactRadicalInParabolic
      dK dN dT (Q.compactParabolicQuotientComodule_projection hC hB)
      (Q.compactRadicalComodule_inclusion hC hB) hb cV hB ρ hρ r

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The nilradical coboundary with the actual transverse coefficient is compact Levi colinear. -/
theorem compactMixedLieCochain_differential_colinear
    (Y : Representations.{u} (Q.compactLieAtLeviGroup hC)) (r a : ℕ) :
    let α := mixedQuotientCochainAction (L) Q.compactRadicalInParabolic Y.action r
    let b := (LieAlgebra.ad ℂ (P.k.comap Q.u.incl)).toLinearMap
    ((differential α.toLinearMap b a).rTensor B).comp
        (Q.compactMixedLieCochainComodule hC hB Y r a).coact =
      (Q.compactMixedLieCochainComodule hC hB Y r (a + 1)).coact.comp (differential α.toLinearMap b a) := by
  exact Q.compactMixed_differential_colinear hC hB Y.coaction Y.action Y.atPoint_action r a

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting an ambient coefficient gives the same colinear mixed coboundary. -/
theorem compactMixedCochain_differential_colinear (Y : Representations.{u} Q.ambientPair) (r a : ℕ) :
    let α := mixedQuotientCochainAction (L) Q.compactRadicalInParabolic (Y.action.comp P.k.incl) r
    let b := (LieAlgebra.ad ℂ (P.k.comap Q.u.incl)).toLinearMap
    ((differential α.toLinearMap b a).rTensor B).comp
        (Q.compactMixedCochainComodule hC hB Y r a).coact =
      (Q.compactMixedCochainComodule hC hB Y r (a + 1)).coact.comp (differential α.toLinearMap b a) := by
  refine Q.compactMixed_differential_colinear hC hB Y.coaction (Y.action.comp P.k.incl) ?_ r a
  intro p x v
  exact (Y.atPoint_action p (P.k.incl x) v).trans
    (congrArg (fun u ↦ Y.action u (atPoint p Y.coaction v))
      (atPoint_natural p P.k.incl.toLinearMap (Q.compactLieAtLeviGroup_adjoint hC) x))

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Below the induction degree, compact Levi invariant mixed cocycles of normalized
opposite induction have compact Levi invariant primitives. -/
theorem normalizedOppositeInduced_compactMixed_invariant_primitive
    (Z : Representations.{u} Q.leviPair) (integral : WithConv (B →ₗ[ℂ] ℂ))
    (hIntegral : CompactHecke.IsLeftIntegral integral) (h₁ : integral (1 : B) = 1)
    (r n : ℕ) (hn : n + 1 < Q.degree) :
    let M := Q.oppositeInducedPair (Q.normalizedLevi Z)
    let α := mixedQuotientCochainAction (L) Q.compactRadicalInParabolic (M.action.comp P.k.incl) r
    let b := (LieAlgebra.ad ℂ (P.k.comap Q.u.incl)).toLinearMap
    ∀ f : Cochain N ((⋀[ℂ]^r T) →ₗ[ℂ] M.V) (n + 1),
      (Q.compactMixedCochainComodule hC hB M r (n + 1)).coact f = f ⊗ₜ[ℂ] (1 : B) →
      differential α.toLinearMap b (n + 1) f = 0 →
      ∃ g : Cochain N ((⋀[ℂ]^r T) →ₗ[ℂ] M.V) n,
        (Q.compactMixedCochainComodule hC hB M r n).coact g = g ⊗ₜ[ℂ] (1 : B) ∧
          differential α.toLinearMap b n g = f := by
  intro M α b f hf hz
  apply CompactHecke.exists_invariant_preimage_of_mem_range
    (Q.compactMixedCochainComodule hC hB M r n)
    (Q.compactMixedCochainComodule hC hB M r (n + 1)) hB integral hIntegral h₁
    (differential α.toLinearMap b n) (Q.compactMixedCochain_differential_colinear hC hB M r n) f hf
  exact ((Q.normalizedOppositeInduced_compactMixed_cochains_exact Z r).1 n hn f).mp hz

end ClassicalFPP.ProperThetaStableParabolic
