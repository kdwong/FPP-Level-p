import ClassicalFPP.SectionFiveQuaternionicOrdinaryLowest
import ClassicalFPP.SectionFiveSites

/-! The lowest type and multiplicity for the canonically retained rows of Proposition 5.2. -/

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

attribute [local irreducible] quaternionicResidualOrdinaryStandardModule

private local instance (s m : ℕ) :
    IsKilling ℝ (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (s m : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie
      (signaturePlaneSign (Fin (s + m)) (Fin s))) := isKilling_complexification
private local instance (s m : ℕ) :
    IsKilling ℂ (originalQuaternionicSymplecticCartanPair (s + m) s).k :=
  originalQuaternionicCompact_isKilling (s + m) s

/-- The actual retained row, with the canonical cutoff from the original
two dominant rows, is lowest with multiplicity one for every continuous
parameter. The degree bound is a conclusion of the retained-site theorem. -/
theorem quaternionicRetainedOrdinaryStandardModule_lowest_multiplicity_one
    {p q : ℕ} (α : Weight p) (β : Weight q) (hβ : Antitone β)
    (hab : zeroLength β ≤ zeroLength α) :
    let a := zeroLength α
    let s := retainedRank β a
    let m := a - s
    let lam := tailWeight β (retainedRank_bounds hβ hab).2.2
    ∀ (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s)),
      (originalQuaternionicCompactWeightData (s + m) s).IsHighestWeight δ
        (originalQuaternionicRowWeight (s + m) s (0 : Weight (s + m)) lam) →
      ∀ x : Fin s → ℝ,
        letI := δ.action
        let S := quaternionicResidualOrdinaryStandardModule s m lam x
        letI := S.coaction
        (originalQuaternionicCompactWeightData (s + m) s).IsLowest S.coaction δ ∧
          Module.finrank ℂ (Hom ℂ (ℂ ⊗[ℝ]
            quaternionicCompactProductCoordinateAlgebra (s + m) s)
            (Fin δ.dim → ℂ) S.V) = 1 := by
  intro a s m lam δ hδ x
  have hrow := retained_weight_bound hβ hab
  exact quaternionicResidualOrdinaryStandardModule_lowest_multiplicity_one
    s m δ lam x hδ hrow.1 hrow.2

end ClassicalFPP.SectionFive
