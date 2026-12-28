import ClassicalFPP.CompactRelativeHomologyDuality
import ClassicalFPP.CompactLeviTangentDimension
import ClassicalFPP.CartanCompactTrace

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups ClassicalFPP.LieCochain
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ ι : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : RationalComodule.AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  (hB : RationalComodule.AlgebraicPointsSeparate B)
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))

local notation "H" => Q.compactLeviTangent hC
local notation "Pm" => Q.compactLieAtLeviGroup hC
local notation "Qm" => Q.compactLeviTangentPair hC hB
local notation "hP" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "hQ" => Q.compactLeviTangentPair_full hC hB
local notation "tr" => trace_quotientAdjoint_eq_zero_of_normalizedIntegral (H) (Pm) (Qm)
  hP hi hB hinc hder hQ (CompactHecke.localUnit D hD (Singleton.singleton i₀))
  (CompactHecke.integralAtTrivial_left D hD i₀ h₀)
  (CompactHecke.integralAtTrivial_one D hD i₀ h₀) P.trace_ad_k
local notation "Det" => compactRelativeDualDeterminant (H) (Pm) (Qm) hP hi hB hinc hder tr

set_option maxHeartbeats 550000 in
/-- In degree \(S\), the relative compact homology with the dual determinant twist
is isomorphic to the relative compact cohomology for the compact Levi pair. -/
def compactLeviRelativeHomologyIsoCohomology (Y : Representations.{u} (Pm)) :
    (compactPairRelativeChainComplex (H) (Pm) (Qm) hP hi hB
      (Representations.tensorProduct (Det) Y hB)).homology Q.degree ≅
    (relativePairCochainComplex (H) (Pm) (Qm) hP hi hB hinc hder Y hQ).homology Q.degree := by
  have h : Q.degree + Q.degree = Module.finrank ℂ (P.k ⧸ (H).toSubmodule) := by
    rw [Q.finrank_compactLeviTangentQuotient hC, two_mul]
  exact compactRelativeHomologyIsoCohomology (H) (Pm) (Qm) hP hi hB hinc hder hQ Y
    D hD i₀ h₀ P.trace_ad_k _ _ h

end ClassicalFPP.ProperThetaStableParabolic
