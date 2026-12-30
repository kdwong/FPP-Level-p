import ClassicalFPP.SectionFourCentralOrdinaryNestedInclusions
import ClassicalFPP.RationalAdjointPairRestriction

/-! Bracket preservation and infinitesimal adjoint actions of the
actual common compact pairs on the two nested parabolics. -/

noncomputable section
open LieAlgebra TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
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
local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "R" => originalContentParabolic n μ hμ
  (central_signedContent_ne_zero s hpos μ hlen hform)

/-- The infinitesimal common compact adjoint action on the ambient Lie
algebra is the bracket with its actual compact tangent inclusion. -/
theorem centralOriginalCommonAmbient_adjoint_differential
    (D : AlgebraicGroupLieAlgebra ℂ A) (x : g) :
    LinearMap.tensorComponent (tangentFunctional A D) ((P).adjoint.coact x) =
      ⁅(P).inclusion D, x⁆ :=
  ABPTV.compactRestriction_differential («P» := originalSymplecticCartanPair n)
    (centralOriginalCommonCompactPairRestriction s hs μ) D x

/-- The full common compact rational action on the actual inner
parabolic preserves its Lie bracket. -/
theorem centralOriginalCommonInnerParabolic_preservesBracket :
    EnvelopingCoaction.PreservesBracket
      (centralOriginalCommonInnerParabolicPair s hs hpos μ hμ hlen hform).adjoint :=
  EnvelopingCoaction.preservesBracket_of_injective _ _
    (centralOriginalCommonAdjoint_preservesBracket s hs μ)
    ((R).l.incl.comp
      (centralOriginalInnerParabolic s hs hpos μ hμ hlen hform).incl)
    (fun _ _ h ↦ Subtype.val_injective (Subtype.val_injective h))
    (centralOriginalCommonInnerParabolicPair_adjoint s hs hpos μ hμ hlen hform)

/-- The full common compact rational action on the actual
compact-Cartan parabolic preserves its Lie bracket. -/
theorem centralOriginalCommonCartanParabolic_preservesBracket :
    EnvelopingCoaction.PreservesBracket
      (centralOriginalCommonCartanParabolicPair s hs hpos μ hμ hlen hform).adjoint :=
  EnvelopingCoaction.preservesBracket_of_injective _ _
    (centralOriginalCommonAdjoint_preservesBracket s hs μ)
    ((G).levi.incl.comp
      (centralOriginalCartanParabolic s hs hpos μ hμ hlen hform).incl)
    (fun _ _ h ↦ Subtype.val_injective (Subtype.val_injective h))
    (centralOriginalCommonCartanParabolicPair_adjoint s hs hpos μ hμ hlen hform)

/-- The rational action on the common Cartan preserves its Lie bracket. -/
theorem centralOriginalCommonCartan_preservesBracket :
    EnvelopingCoaction.PreservesBracket
      (centralOriginalCommonCartanPair s hs μ hlen hform).adjoint :=
  EnvelopingCoaction.preservesBracket_of_injective _ _
    (centralOriginalCommonAdjoint_preservesBracket s hs μ)
    (centralCommonCartan s hs).incl Subtype.val_injective
    (centralOriginalCommonCartanPair_adjoint s hs μ hlen hform)

/-- The differentiated action on the actual inner parabolic is its
adjoint action by the compact tangent inclusion. -/
theorem centralOriginalCommonInnerParabolic_adjoint_differential
    (D : AlgebraicGroupLieAlgebra ℂ A)
    (x : centralOriginalInnerParabolic s hs hpos μ hμ hlen hform) :
    LinearMap.tensorComponent (tangentFunctional A D)
      ((centralOriginalCommonInnerParabolicPair s hs hpos μ hμ hlen hform).adjoint.coact x) =
      ⁅(centralOriginalCommonInnerParabolicPair s hs hpos μ hμ hlen hform).inclusion D, x⁆ :=
  adjointDifferential_of_injective (P)
    (centralOriginalCommonInnerParabolicPair s hs hpos μ hμ hlen hform)
    ((R).l.incl.comp
      (centralOriginalInnerParabolic s hs hpos μ hμ hlen hform).incl)
    (fun _ _ h ↦ Subtype.val_injective (Subtype.val_injective h))
    (centralOriginalCommonInnerParabolicPair_inclusion s hs hpos μ hμ hlen hform)
    (centralOriginalCommonInnerParabolicPair_adjoint s hs hpos μ hμ hlen hform)
    (centralOriginalCommonAmbient_adjoint_differential s hs μ) D x

/-- The differentiated action on the actual compact-Cartan parabolic
is likewise its adjoint action by the compact tangent inclusion. -/
theorem centralOriginalCommonCartanParabolic_adjoint_differential
    (D : AlgebraicGroupLieAlgebra ℂ A)
    (x : centralOriginalCartanParabolic s hs hpos μ hμ hlen hform) :
    LinearMap.tensorComponent (tangentFunctional A D)
      ((centralOriginalCommonCartanParabolicPair s hs hpos μ hμ hlen hform).adjoint.coact x) =
      ⁅(centralOriginalCommonCartanParabolicPair s hs hpos μ hμ hlen hform).inclusion D, x⁆ :=
  adjointDifferential_of_injective (P)
    (centralOriginalCommonCartanParabolicPair s hs hpos μ hμ hlen hform)
    ((G).levi.incl.comp
      (centralOriginalCartanParabolic s hs hpos μ hμ hlen hform).incl)
    (fun _ _ h ↦ Subtype.val_injective (Subtype.val_injective h))
    (centralOriginalCommonCartanParabolicPair_inclusion s hs hpos μ hμ hlen hform)
    (centralOriginalCommonCartanParabolicPair_adjoint s hs hpos μ hμ hlen hform)
    (centralOriginalCommonAmbient_adjoint_differential s hs μ) D x

/-- The differentiated rational action on the common Cartan is its
adjoint action by the compact tangent inclusion. -/
theorem centralOriginalCommonCartan_adjoint_differential
    (D : AlgebraicGroupLieAlgebra ℂ A) (x : centralCommonCartan s hs) :
    LinearMap.tensorComponent (tangentFunctional A D)
      ((centralOriginalCommonCartanPair s hs μ hlen hform).adjoint.coact x) =
      ⁅(centralOriginalCommonCartanPair s hs μ hlen hform).inclusion D, x⁆ :=
  adjointDifferential_of_injective (P)
    (centralOriginalCommonCartanPair s hs μ hlen hform)
    (centralCommonCartan s hs).incl Subtype.val_injective
    (centralOriginalCommonCartanPair_inclusion s hs μ hlen hform)
    (centralOriginalCommonCartanPair_adjoint s hs μ hlen hform)
    (centralOriginalCommonAmbient_adjoint_differential s hs μ) D x

end ClassicalFPP.SectionFour
