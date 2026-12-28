import ClassicalFPP.CompactLeviUntwistedDuality
import ClassicalFPP.CompactRelativeDualityCycles

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups ClassicalFPP.LieCochain
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic
universe u

variable {A₀ B g₀ ι : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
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
local notation "W" => P.k ⧸ LieSubalgebra.toSubmodule (H)
local notation "C" => compactPairRelativeCoefficientFunctor (H) (Pm) (Qm) hP hi hB

variable (Y : Representations.{u} (Q.compactLieAtLeviGroup hC))
  (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (P.k ⧸ LieSubalgebra.toSubmodule (Q.compactLeviTangent hC)))
      (P.k ⧸ LieSubalgebra.toSubmodule (Q.compactLeviTangent hC)))
    ≃ₗ[ℂ] ℂ)

local notation "uY" => Q.compactLeviDeterminantUntwist hC hB (tr) Y ε
local notation "K" => compactPairRelativeChainComplex (H) (Pm) (Qm) hP hi hB Y
local notation "L" => relativePairCochainComplex (H) (Pm) (Qm) hP hi hB hinc hder Y hQ
local notation "aY" => Functor.mapIso (C) (uY)

/-- The actual untwisted middle-degree comparison has an explicit map on cycles. -/
def compactLeviUntwistedDualityCyclesMap : (K).cycles Q.degree ⟶ (L).cycles Q.degree :=
  HomologicalComplex.cyclesMap (aY).inv Q.degree ≫
    compactRelativeDualityCyclesMap (H) (Pm) (Qm) hP hi hB hinc hder hQ Y
      D hD i₀ h₀ P.trace_ad_k Q.degree Q.degree
        (by rw [Q.finrank_compactLeviTangentQuotient hC, two_mul])

local notation "dY" => Q.compactLeviUntwistedDualityCyclesMap hC hB D hD i₀ h₀ Y ε

set_option backward.isDefEq.respectTransparency false in
/-- Its cocycle term is the actual complementary contraction after inverse determinant untwisting. -/
theorem compactLeviUntwistedDualityCyclesMap_i :
    (dY) ≫ (L).iCycles Q.degree =
      (K).iCycles Q.degree ≫ (aY).inv.f Q.degree ≫
        (compactRelativeDualityTerm (H) (Pm) (Qm) hP hi hB hinc hder hQ Y (tr) D hD i₀ h₀
          (show Q.degree + Q.degree = Module.finrank ℂ (W) by
            rw [Q.finrank_compactLeviTangentQuotient hC, two_mul])).toModuleIso.hom := by
  unfold compactLeviUntwistedDualityCyclesMap
  rw [Category.assoc, compactRelativeDualityCyclesMap_i, ← Category.assoc]
  exact (congrArg (· ≫ (compactRelativeDualityTerm (H) (Pm) (Qm) hP hi hB hinc hder hQ
      Y (tr) D hD i₀ h₀ (by rw [Q.finrank_compactLeviTangentQuotient hC, two_mul])).toModuleIso.hom)
    (HomologicalComplex.cyclesMap_i (aY).inv Q.degree)).trans (Category.assoc _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Its cocycle class is the image under the existing untwisted relative homology isomorphism. -/
theorem compactLeviUntwistedDualityCyclesMap_homologyπ :
    (dY) ≫ (L).homologyπ Q.degree =
      (K).homologyπ Q.degree ≫
        (Q.compactLeviRelativeHomologyIsoCohomologyUntwisted hC hB D hD i₀ h₀ Y ε).hom := by
  unfold compactLeviUntwistedDualityCyclesMap
  rw [Category.assoc, compactRelativeDualityCyclesMap_homologyπ, ← Category.assoc]
  exact (congrArg (· ≫ (Q.compactLeviRelativeHomologyIsoCohomology hC hB D hD i₀ h₀ Y).hom)
    (HomologicalComplex.homologyπ_naturality (aY).inv Q.degree).symm).trans (Category.assoc _ _ _)

end ClassicalFPP.ProperThetaStableParabolic
