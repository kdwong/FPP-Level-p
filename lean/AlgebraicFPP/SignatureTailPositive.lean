import AlgebraicFPP.SignatureTailProjection
import ClassicalFPP.SectionSixStandardCompactPositive

/-! Restriction of the standard positive element to the retained rotation planes. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor TauCeti.Comodule Langlands.LinearAlgebraicGroups
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)

variable {r t : ℕ} (hr : r ≤ a) (ht : t ≤ b)
  {A₁ : Type} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  (P₁ : CartanPair A₁ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t)))
open SectionSeven
local notation "ψ" => signaturePairedComplexificationEquiv (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "j₀" => tailAxes (ε := ε) (δ := δ) hr ht
open SectionEight
variable [P.pairCoordinates.Presentation] [P₁.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
  (hθ₁ : P₁.theta = signatureRealCartan (Fin ε) (Fin r) (Fin δ) (Fin t))
  (D₁ : CompactWeightData P₁)
  (hD₁ : D₁.h = signatureStandardCompactCartan (Fin ε) (Fin r) (Fin δ) (Fin t) P₁)

local notation "q₀" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "q₁" => signatureChosenCompactCartanEquiv (Fin ε) (Fin r) (Fin δ) (Fin t) P₁ D₁ hθ₁ hD₁

private theorem tail_positive_coordinate :
    signaturePositivePlaneCoordinate a b ∘ tailSlots hr ht = signaturePositivePlaneCoordinate r t := by
  funext i
  rcases i with i | i
  · change ((a - (a - r + i.val) : ℕ) : ℂ) = ((r - i.val : ℕ) : ℂ)
    rw [show a - (a - r + i.val) = r - i.val by omega]
  change ((b - (b - t + i.val) : ℕ) : ℂ) = ((t - i.val : ℕ) : ℂ)
  rw [show b - (b - t + i.val) = t - i.val by omega]

include hθ hD hθ₁ hD₁ in
theorem signature_tail_positive
    (p : D.h →ₗ[ℂ] D₁.h)
    (hp : ∀ H : D.h, ((φ) H.val.val).val.submatrix (j₀) (j₀) = ((ψ) (p H).val.val).val)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (hpos₁ : D₁.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P₁ D₁ hθ₁ hD₁) :
    p D.positiveElement = D₁.positiveElement := by
  let f := signatureTailProjection P hr ht P₁ hθ D hD hθ₁ D₁ hD₁
  have he (H : D.h) : p H = f H :=
    Subtype.ext (Subtype.ext ((ψ).injective (Subtype.ext
      ((hp H).symm.trans (signatureTailProjection_matrix P hr ht P₁ hθ D hD hθ₁ D₁ hD₁ H)))))
  apply (q₁).injective
  rw [he,hpos,hpos₁]
  unfold signatureChosenPositiveElement
  exact (signatureTailProjection_coordinates P hr ht P₁ hθ D hD hθ₁ D₁ hD₁ _).trans
    ((congrArg (fun v : Fin a ⊕ Fin b → ℂ ↦ v ∘ tailSlots hr ht)
      ((q₀).apply_symm_apply _)).trans
      ((tail_positive_coordinate hr ht).trans ((q₁).apply_symm_apply _).symm))

end ClassicalFPP.SectionSix
