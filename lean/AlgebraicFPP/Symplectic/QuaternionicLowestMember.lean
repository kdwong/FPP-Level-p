import SharedGK.Modules.Basic
import ClassicalFPP.SectionFiveQuaternionicOrdinaryLowest

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

private local instance (s m : ℕ) :
    IsKilling ℝ (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (s m : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie
      (signaturePlaneSign (Fin (s + m)) (Fin s))) := isKilling_complexification
private local instance (s m : ℕ) :
    IsKilling ℂ (originalQuaternionicSymplecticCartanPair (s + m) s).k :=
  originalQuaternionicCompact_isKilling (s + m) s


set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicResidualOrdinaryStandardModule
set_option allowUnsafeReducibility true in
attribute [local irreducible] CartanPair.ordinaryMember OrdinaryInduction.NormalizedData.parameterFunctor

/-- The compact minimum and the dimension of its multiplicity space,
with both conclusions expressed on the same normalized ordinary module. -/
theorem quaternionic_standard_lowest_once (s m : ℕ)
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (k : Weight s) (x : Fin s → ℝ)
    (hδ : (originalQuaternionicCompactWeightData (s + m) s).IsHighestWeight δ
      (originalQuaternionicRowWeight (s + m) s 0 k))
    (hk : Antitone k) (hm : ∀ i, k i ≤ 2 * m + 1) :
    let Y := quaternionicResidualOrdinaryStandardModule s m k x
    letI := δ.action
    letI := Y.coaction
    (originalQuaternionicCompactWeightData (s + m) s).IsLowest Y.coaction δ ∧
      Module.finrank ℂ (Hom ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s)
        (Fin δ.dim → ℂ) Y.V) = 1 :=
  quaternionicResidualOrdinaryStandardModule_lowest_multiplicity_one s m δ k x hδ hk hm

end ClassicalFPP.SectionFive
