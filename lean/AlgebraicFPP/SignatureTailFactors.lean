import AlgebraicFPP.SignatureTailTorus
import AlgebraicFPP.SupportedFactorProjection
import AlgebraicFPP.SignatureTailProjection

/-! The two Cartan projections of the Levi isomorphism on the retained planes. -/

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
local notation "b₀" => Basis.ofEquivFun (q₀)
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B] {Q : ProperThetaStableParabolic P B}
  [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
local notation "l₀" => SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "X₀" => Q.grading.val
local notation "S₀" => Set.range (j₀)
local notation "U" => block (φ) (S₀) (X₀)
local notation "L₂" => block (φ) (S₀)ᶜ (X₀)

theorem signature_tail_first
    (e : (ℂ ⊗[ℝ] l₀) ≃ₗ⁅ℂ⁆ (U))
    (L : ((ℂ ⊗[ℝ] l₀) × (L₂)) ≃ₗ⁅ℂ⁆ Q.l)
    (hL : ∀ x y, (L (x,y)).val = (e x).val + y.val)
    (hM : ∀ x, ((φ) (e x).val).val.submatrix (j₀) (j₀) = ((ψ) x).val)
    (p : D.h →ₗ[ℂ] D₁.h)
    (hp : ∀ H : D.h, ((φ) H.val.val).val.submatrix (j₀) (j₀) = ((ψ) (p H).val.val).val)
    (H : D.h) :
    (L.symm (Q.leviPair.inclusion (C.tangent H))).1 = (p H).val.val := by
  let X := Q.leviPair.inclusion (C.tangent H)
  have he : X.val = H.val.val := C.tangent_eq H
  have hh := first_submatrix (φ) (X₀) (j₀) e L hL X
  rw [he] at hh
  exact (ψ).injective (Subtype.ext (((hM (L.symm X).1).symm.trans hh).trans (hp H)))

theorem signature_tail_second
    (e : (ℂ ⊗[ℝ] l₀) ≃ₗ⁅ℂ⁆ (U))
    (L : ((ℂ ⊗[ℝ] l₀) × (L₂)) ≃ₗ⁅ℂ⁆ Q.l)
    (hL : ∀ x y, (L (x,y)).val = (e x).val + y.val)
    (i : Fin r ⊕ Fin t) :
    (L.symm (Q.leviPair.inclusion (C.tangent ((b₀) (tailSlots hr ht i))))).2 = 0 := by
  apply second_zero_of_supported (φ) (X₀) (j₀) e L hL
  let H := (b₀) (tailSlots hr ht i)
  have he : (Q.leviPair.inclusion (C.tangent H)).val = H.val.val := C.tangent_eq H
  rw [he]
  dsimp only [H]
  rw [signature_axis_diagonal P hθ D hD]
  exact (tailSlots_extends (ε := ε) (δ := δ) hr ht i).support

end ClassicalFPP.SectionSix
