import ClassicalFPP.CompactLeviUntwistedDuality
import ClassicalFPP.CompactRelativeFreeCohomology

noncomputable section

open CategoryTheory CategoryTheory.Limits ClassicalFPP.LieCochain
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups WithConv
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ ι : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))

local notation "H" => Q.compactLeviTangent hC
local notation "MPair" => Q.compactLieAtLeviGroup hC
local notation "HPair" => Q.compactLeviTangentPair hC hB
local notation "hbr" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hadj" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "hFull" => Q.compactLeviTangentPair_full hC hB
local notation "W" => P.k ⧸ LieSubalgebra.toSubmodule (Q.compactLeviTangent hC)
local notation "m" => Module.finrank ℂ (W)
local notation "integral" => CompactHecke.localUnit D hD (Singleton.singleton i₀)
local notation "hleft" => CompactHecke.integralAtTrivial_left D hD i₀ h₀
local notation "hone" => CompactHecke.integralAtTrivial_one D hD i₀ h₀
local notation "htrace" => trace_quotientAdjoint_eq_zero_of_normalizedIntegral
  H MPair HPair hbr hadj hB hinc hder hFull integral hleft hone P.trace_ad_k
local notation "Chains" => compactPairRelativeCoefficientFunctor H MPair HPair hbr hadj hB

set_option maxHeartbeats 700000 in
/-- Untwisted compact relative duality in every pair of complementary degrees. -/
def compactLeviRelativeHomologyIsoCohomologyUntwistedAt
    (Y : Representations.{u} (Q.compactLieAtLeviGroup hC))
    (ε : Module.Dual ℂ (⋀[ℂ]^m (W)) ≃ₗ[ℂ] ℂ)
    (j k : ℕ) (hjk : j + k = 2 * Q.degree) :
    (compactPairRelativeChainComplex H MPair HPair hbr hadj hB Y).homology j ≅
      (relativePairCochainComplex H MPair HPair hbr hadj hB hinc hder Y hFull).homology k :=
  HomologicalComplex.homologyMapIso
    ((Chains).mapIso (Q.compactLeviDeterminantUntwist hC hB htrace Y ε)).symm j ≪≫
    compactRelativeHomologyIsoCohomology H MPair HPair hbr hadj hB hinc hder hFull Y
      D hD i₀ h₀ P.trace_ad_k j k (hjk.trans (Q.finrank_compactLeviTangentQuotient hC).symm)

include D hD i₀ h₀ in
set_option maxHeartbeats 900000 in
/-- Compact relative homology of a compact-nilradical-free coefficient vanishes above the induction degree. -/
theorem compactRelativeHomology_isZero_of_free
    (Y : Representations.{u} (Q.compactLieAtLeviGroup hC))
    (hfree : letI := Module.compHom Y.V (Q.compactRadicalEnvelopingAction hC Y).toRingHom
      Module.Free (UniversalEnvelopingAlgebra ℂ (P.k.comap Q.u.incl)) Y.V)
    (j : ℕ) (hj : Q.degree < j) :
    IsZero ((compactPairRelativeChainComplex H MPair HPair hbr hadj hB Y).homology j) := by
  by_cases htop : j ≤ 2 * Q.degree
  · obtain ⟨ε⟩ := Q.compactLeviDeterminantLine_nonempty_scalarEquiv hC
    let k := 2 * Q.degree - j
    have hk : k < Q.degree := by dsimp only [k]; omega
    have hjk : j + k = 2 * Q.degree := by dsimp only [k]; omega
    exact (Q.compactRelativeCohomology_isZero_of_free hC hB Y hfree
      integral hleft hone k hk).of_iso
        (Q.compactLeviRelativeHomologyIsoCohomologyUntwistedAt hC hB D hD i₀ h₀ Y ε j k hjk)
  · have hm : m < j := by rw [Q.finrank_compactLeviTangentQuotient hC]; omega
    exact (HomologicalComplex.ExactAt.of_isZero
      (compactPairRelativeChain_isZero H MPair HPair hbr hadj hB hinc hder hFull Y j hm)).isZero_homology

end ClassicalFPP.ProperThetaStableParabolic
