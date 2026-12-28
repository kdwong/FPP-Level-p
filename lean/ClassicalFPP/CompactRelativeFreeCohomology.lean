import ClassicalFPP.CompactRelativeFreeVanishing
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

noncomputable section

open CategoryTheory CategoryTheory.Limits
open ClassicalFPP.LieCochain ClassicalFPP.RationalComodule Langlands.RealCoveringGroups WithConv
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (Y : Representations.{u} (Q.compactLieAtLeviGroup hC))

local notation "H" => Q.compactLeviTangent hC
local notation "MPair" => Q.compactLieAtLeviGroup hC
local notation "HPair" => Q.compactLeviTangentPair hC hB
local notation "hbr" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hadj" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "hFull" => Q.compactLeviTangentPair_full hC hB
local notation "C" => relativePairCochains H MPair HPair hbr hadj hB hinc hder Y
local notation "d" => relativePairCochainDifferential H MPair HPair hbr hadj hB hinc hder Y hFull
local notation "K" => relativePairCochainComplex H MPair HPair hbr hadj hB hinc hder Y hFull

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compact relative cohomology of a compact-nilradical-free coefficient vanishes below the induction degree. -/
theorem compactRelativeCohomology_isZero_of_free
    (hfree : letI := Module.compHom Y.V (Q.compactRadicalEnvelopingAction hC Y).toRingHom
      Module.Free (UniversalEnvelopingAlgebra ℂ (P.k.comap Q.u.incl)) Y.V)
    (integral : WithConv (B →ₗ[ℂ] ℂ)) (hIntegral : CompactHecke.IsLeftIntegral integral)
    (h₁ : integral (1 : B) = 1) (n : ℕ) (hn : n < Q.degree) : IsZero ((K).homology n) := by
  have hd (i : ℕ) : (K).d i (i + 1) = ModuleCat.ofHom (d i) :=
    CochainComplex.of_d (fun j ↦ ModuleCat.of ℂ (C j)) (fun j ↦ ModuleCat.ofHom (d j)) i
  apply HomologicalComplex.ExactAt.isZero_homology
  cases n with
  | zero =>
    rw [HomologicalComplex.exactAt_iff' (K) 0 0 1 (by simp) (by simp)]
    apply ModuleCat.shortComplex_exact
    change Function.Exact ((K).d 0 0).hom ((K).d 0 1).hom
    rw [(K).shape 0 0 (by simp), hd]
    change Function.Exact (0 : C 0 →ₗ[ℂ] C 0) (d 0)
    have hinj := Q.compactRelativeCochain_zero_injective_of_free hC hB Y hfree hn
    intro f
    constructor
    · intro hf
      have he : f = 0 := hinj (by simpa only [map_zero] using hf)
      exact ⟨0, by simpa only [LinearMap.zero_apply] using he.symm⟩
    · rintro ⟨g, hg⟩
      change 0 = f at hg
      rw [← hg, map_zero]
  | succ n =>
    rw [HomologicalComplex.exactAt_iff' (K) n (n + 1) (n + 2) (by simp) (by simp)]
    apply ModuleCat.shortComplex_exact
    change Function.Exact ((K).d n (n + 1)).hom ((K).d (n + 1) (n + 2)).hom
    rw [hd, hd]
    exact Q.compactRelativeCochains_exact_of_free hC hB Y hfree integral hIntegral h₁ n hn

end ClassicalFPP.ProperThetaStableParabolic
