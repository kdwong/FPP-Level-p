import ClassicalFPP.SectionFourCentralOrdinaryIntersectionSubspaces
import ClassicalFPP.SectionFourCentralOrdinaryCartanProjection
import ClassicalFPP.RationalComoduleProduct

/-! Rational actions on the two actual nested parabolics. -/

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
local notation "Q" => originalContentParabolic n μ hμ
  (central_signedContent_ne_zero s hpos μ hlen hform)

local instance : TauCeti.Comodule ℂ A g := (P).adjoint

/-- The actual inner Lie parabolic is the rational intersection subspace,
with its nested carrier retained. -/
def centralOriginalInnerIntersectionEquiv :
    centralOriginalInnerParabolic s hs hpos μ hμ hlen hform ≃ₗ[ℂ]
      centralOriginalCommonInnerParabolicSubcomodule s hs hpos μ hμ hlen hform where
  toFun X := by
    have h : X.val.val ∈
        (centralOriginalCommonInnerParabolicSubcomodule
          s hs hpos μ hμ hlen hform).toSubmodule := by
      rw [centralOriginalCommonInnerParabolicSubcomodule_carrier]
      exact ⟨X.property, X.val.property⟩
    exact ⟨X.val.val, h⟩
  invFun X := by
    have h : X.val ∈
        (centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform).toSubmodule ⊓
          (originalContentParabolic n μ hμ
            (central_signedContent_ne_zero s hpos μ hlen hform)).l.toSubmodule := by
      rw [← centralOriginalCommonInnerParabolicSubcomodule_carrier]
      exact X.property
    exact ⟨⟨X.val, h.2⟩, h.1⟩
  left_inv X := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv X := by apply Subtype.ext; rfl
  map_add' X Y := by apply Subtype.ext; rfl
  map_smul' a X := by apply Subtype.ext; rfl

/-- The actual compact-Cartan Lie parabolic is the second rational
intersection subspace, with its nested carrier retained. -/
def centralOriginalCartanIntersectionEquiv :
    centralOriginalCartanParabolic s hs hpos μ hμ hlen hform ≃ₗ[ℂ]
      centralOriginalCommonCartanParabolicSubcomodule s hs μ where
  toFun X := by
    have h : X.val.val ∈
        (centralOriginalCommonCartanParabolicSubcomodule s hs μ).toSubmodule := by
      rw [centralOriginalCommonCartanParabolicSubcomodule_carrier
        s hs hpos μ hμ hlen hform]
      exact ⟨X.property, X.val.property⟩
    exact ⟨X.val.val, h⟩
  invFun X := by
    have h : X.val ∈
        (originalContentParabolic n μ hμ
          (central_signedContent_ne_zero s hpos μ hlen hform)).q.toSubmodule ⊓
        (G).levi.toSubmodule := by
      rw [← centralOriginalCommonCartanParabolicSubcomodule_carrier
        s hs hpos μ hμ hlen hform]
      exact X.property
    exact ⟨⟨X.val, h.2⟩, h.1⟩
  left_inv X := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv X := by apply Subtype.ext; rfl
  map_add' X Y := by apply Subtype.ext; rfl
  map_smul' a X := by apply Subtype.ext; rfl

/-- Rational action of the full common compact group on the actual
inner parabolic. -/
def centralOriginalCommonInnerParabolicCoaction :
    TauCeti.Comodule ℂ A
      (centralOriginalInnerParabolic s hs hpos μ hμ hlen hform) :=
  transport
    (centralOriginalCommonInnerParabolicSubcomodule
      s hs hpos μ hμ hlen hform).instComodule
    (centralOriginalInnerIntersectionEquiv s hs hpos μ hμ hlen hform)

/-- Rational action of the full common compact group on the actual
compact-Cartan parabolic. -/
def centralOriginalCommonCartanParabolicCoaction :
    TauCeti.Comodule ℂ A
      (centralOriginalCartanParabolic s hs hpos μ hμ hlen hform) :=
  transport
    (centralOriginalCommonCartanParabolicSubcomodule s hs μ).instComodule
    (centralOriginalCartanIntersectionEquiv s hs hpos μ hμ hlen hform)

/-- The actual inner parabolic together with the full common compact
stabilizer and its rational action. -/
def centralOriginalCommonInnerParabolicPair :
    PairCoordinates A (centralOriginalInnerParabolic s hs hpos μ hμ hlen hform) where
  inclusion :=
    (centralOriginalInnerCartanLift s hs hpos μ hμ hlen hform).comp
      (centralOriginalCommonCartanPair s hs μ hlen hform).inclusion
  adjoint := centralOriginalCommonInnerParabolicCoaction s hs hpos μ hμ hlen hform

/-- The actual compact-Cartan parabolic together with the full common
compact stabilizer and its rational action. -/
def centralOriginalCommonCartanParabolicPair :
    PairCoordinates A (centralOriginalCartanParabolic s hs hpos μ hμ hlen hform) where
  inclusion :=
    (centralOriginalCartanLift s hs hpos μ hμ hlen hform).comp
      (centralOriginalCommonCartanPair s hs μ hlen hform).inclusion
  adjoint := centralOriginalCommonCartanParabolicCoaction s hs hpos μ hμ hlen hform

/-- The rational action on the inner parabolic is the restriction of
the full common compact adjoint action on the ambient Lie algebra. -/
theorem centralOriginalCommonInnerParabolicPair_adjoint :
    (((Q).l.incl.toLinearMap.comp
        (centralOriginalInnerParabolic s hs hpos μ hμ hlen hform).incl.toLinearMap).rTensor A).comp
      (centralOriginalCommonInnerParabolicPair s hs hpos μ hμ hlen hform).adjoint.coact =
    (P).adjoint.coact.comp
      ((Q).l.incl.toLinearMap.comp
        (centralOriginalInnerParabolic s hs hpos μ hμ hlen hform).incl.toLinearMap) := by
  let S := centralOriginalCommonInnerParabolicSubcomodule s hs hpos μ hμ hlen hform
  let e := centralOriginalInnerIntersectionEquiv s hs hpos μ hμ hlen hform
  letI := S.instComodule
  letI := centralOriginalCommonInnerParabolicCoaction s hs hpos μ hμ hlen hform
  exact (S.subtype.comp (transportHom S.instComodule e)).map_coact

/-- The rational action on the compact-Cartan parabolic is likewise
the restriction of the full common compact adjoint action. -/
theorem centralOriginalCommonCartanParabolicPair_adjoint :
    (((G).levi.incl.toLinearMap.comp
        (centralOriginalCartanParabolic s hs hpos μ hμ hlen hform).incl.toLinearMap).rTensor A).comp
      (centralOriginalCommonCartanParabolicPair s hs hpos μ hμ hlen hform).adjoint.coact =
    (P).adjoint.coact.comp
      ((G).levi.incl.toLinearMap.comp
        (centralOriginalCartanParabolic s hs hpos μ hμ hlen hform).incl.toLinearMap) := by
  let S := centralOriginalCommonCartanParabolicSubcomodule s hs μ
  let e := centralOriginalCartanIntersectionEquiv s hs hpos μ hμ hlen hform
  letI := S.instComodule
  letI := centralOriginalCommonCartanParabolicCoaction s hs hpos μ hμ hlen hform
  exact (S.subtype.comp (transportHom S.instComodule e)).map_coact

/-- The nested inner pair has the original common compact tangent
inclusion after passage to the ambient Lie algebra. -/
theorem centralOriginalCommonInnerParabolicPair_inclusion :
    ((Q).l.incl.comp
      (centralOriginalInnerParabolic s hs hpos μ hμ hlen hform).incl).comp
        (centralOriginalCommonInnerParabolicPair s hs hpos μ hμ hlen hform).inclusion =
      (P).inclusion := by
  exact centralOriginalCommonCartanPair_inclusion s hs μ hlen hform

/-- The nested compact-Cartan pair has the same original common
compact tangent inclusion after passage to the ambient Lie algebra. -/
theorem centralOriginalCommonCartanParabolicPair_inclusion :
    ((G).levi.incl.comp
      (centralOriginalCartanParabolic s hs hpos μ hμ hlen hform).incl).comp
        (centralOriginalCommonCartanParabolicPair s hs hpos μ hμ hlen hform).inclusion =
      (P).inclusion := by
  exact centralOriginalCommonCartanPair_inclusion s hs μ hlen hform

end ClassicalFPP.SectionFour
