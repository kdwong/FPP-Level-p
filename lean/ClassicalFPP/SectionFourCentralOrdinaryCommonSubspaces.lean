import ClassicalFPP.SectionFourCentralOrdinaryComparisonCompactMaps
import ClassicalFPP.RationalComoduleCorestrictionSubmodule

/-! Rational stability of the actual parabolics under the full common
compact stabilizer. -/

noncomputable section
open LieAlgebra TauCeti.Comodule Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "A" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs μ
local notation "P" => centralOriginalCommonAmbientPair s hs μ

/-- The common rational adjoint action is the restriction of the actual
ordinary compact stabilizer action. -/
theorem centralOriginalCommonAdjoint_eq_corestrict_ordinary :
    corestrictRationalComodule
        (centralOriginalCommonOrdinaryComplexRestriction s hs μ).toCoalgHom
        (centralOriginalOrdinaryAmbientPair s hs).adjoint = (P).adjoint := by
  change corestrictRationalComodule
      (centralOriginalCommonOrdinaryComplexRestriction s hs μ).toCoalgHom
      (corestrictRationalComodule
        (centralOriginalOrdinaryComplexRestriction s hs).toCoalgHom
        (originalSymplecticCartanPair n).pairCoordinates.adjoint) =
    corestrictRationalComodule
      (centralOriginalCommonComplexRestriction s hs μ).toCoalgHom
      (originalSymplecticCartanPair n).pairCoordinates.adjoint
  rw [corestrictRationalComodule_comp,
    centralOriginalCommonOrdinaryComplex_comp]

/-- The common rational adjoint action is also the restriction of the
actual original compact Levi action. -/
theorem centralOriginalCommonAdjoint_eq_corestrict_contentLevi :
    corestrictRationalComodule
        (centralOriginalCommonLeviComplexRestriction s hs μ).toCoalgHom
        (originalCompactLeviAmbientPair n (signedContent μ)).adjoint = (P).adjoint := by
  change corestrictRationalComodule
      (centralOriginalCommonLeviComplexRestriction s hs μ).toCoalgHom
      (corestrictRationalComodule
        (compactLeviComplexRestriction n (signedContent μ)).toCoalgHom
        (originalSymplecticCartanPair n).pairCoordinates.adjoint) =
    corestrictRationalComodule
      (centralOriginalCommonComplexRestriction s hs μ).toCoalgHom
      (originalSymplecticCartanPair n).pairCoordinates.adjoint
  rw [corestrictRationalComodule_comp,
    centralOriginalCommonLeviComplex_comp]

/-- The outer ordinary parabolic remains a rational invariant subspace
under the full common compact stabilizer. -/
def centralOriginalCommonOrdinaryParabolicSubcomodule :
    letI := (P).adjoint
    TauCeti.Subcomodule ℂ A g :=
  transportSubcomodule
    (corestrictRationalComodule
      (centralOriginalCommonOrdinaryComplexRestriction s hs μ).toCoalgHom
      (centralOriginalOrdinaryAmbientPair s hs).adjoint)
    (P).adjoint
    (centralOriginalCommonAdjoint_eq_corestrict_ordinary s hs μ)
    (corestrictSubcomodule
      (centralOriginalCommonOrdinaryComplexRestriction s hs μ).toCoalgHom
      (centralOriginalOrdinaryAmbientPair s hs).adjoint
      (centralOriginalOrdinaryParabolicSubcomodule s hs hpos μ hμ hlen hform))

/-- The original theta-stable parabolic remains a rational invariant
subspace under the full common compact stabilizer. -/
def centralOriginalCommonContentParabolicSubcomodule :
    letI := (P).adjoint
    TauCeti.Subcomodule ℂ A g :=
  transportSubcomodule
    (corestrictRationalComodule
      (centralOriginalCommonLeviComplexRestriction s hs μ).toCoalgHom
      (originalCompactLeviAmbientPair n (signedContent μ)).adjoint)
    (P).adjoint
    (centralOriginalCommonAdjoint_eq_corestrict_contentLevi s hs μ)
    (corestrictSubcomodule
      (centralOriginalCommonLeviComplexRestriction s hs μ).toCoalgHom
      (originalCompactLeviAmbientPair n (signedContent μ)).adjoint
      (originalGradedParabolicSubcomodule n (signedContent μ)))

/-- The rationally invariant outer parabolic has exactly its original
root-theoretic underlying subspace. -/
theorem centralOriginalCommonOrdinaryParabolicSubcomodule_carrier :
    letI := (P).adjoint
    (centralOriginalCommonOrdinaryParabolicSubcomodule
      s hs hpos μ hμ hlen hform).toSubmodule =
      (centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform).toSubmodule := by
  let c := (centralOriginalOrdinaryAmbientPair s hs).adjoint
  let r := (centralOriginalCommonOrdinaryComplexRestriction s hs μ).toCoalgHom
  let d := (P).adjoint
  let S := centralOriginalOrdinaryParabolicSubcomodule s hs hpos μ hμ hlen hform
  change (transportSubcomodule (corestrictRationalComodule r c) d
      (centralOriginalCommonAdjoint_eq_corestrict_ordinary s hs μ)
      (corestrictSubcomodule r c S)).toSubmodule = _
  calc
    _ = (letI := corestrictRationalComodule r c
         (corestrictSubcomodule r c S).toSubmodule) :=
      transportSubcomodule_toSubmodule _ _ _ _
    _ = (letI := c; S.toSubmodule) := corestrictSubcomodule_toSubmodule r c S
    _ = _ := rfl

/-- The rationally invariant theta-stable parabolic has exactly its
original root-theoretic underlying subspace. -/
theorem centralOriginalCommonContentParabolicSubcomodule_carrier :
    letI := (P).adjoint
    (centralOriginalCommonContentParabolicSubcomodule s hs μ).toSubmodule =
      (originalContentParabolic n μ hμ
        (central_signedContent_ne_zero s hpos μ hlen hform)).q.toSubmodule := by
  let c := (originalCompactLeviAmbientPair n (signedContent μ)).adjoint
  let r := (centralOriginalCommonLeviComplexRestriction s hs μ).toCoalgHom
  let d := (P).adjoint
  let S := originalGradedParabolicSubcomodule n (signedContent μ)
  change (transportSubcomodule (corestrictRationalComodule r c) d
      (centralOriginalCommonAdjoint_eq_corestrict_contentLevi s hs μ)
      (corestrictSubcomodule r c S)).toSubmodule = _
  calc
    _ = (letI := corestrictRationalComodule r c
         (corestrictSubcomodule r c S).toSubmodule) :=
      transportSubcomodule_toSubmodule _ _ _ _
    _ = (letI := c; S.toSubmodule) := corestrictSubcomodule_toSubmodule r c S
    _ = _ := rfl

end ClassicalFPP.SectionFour
