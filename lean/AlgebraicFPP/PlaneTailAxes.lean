import SharedGK.Modules.Basic
import AlgebraicFPP.SignatureTailFactors
import AlgebraicFPP.PlaneFactorAxis
import AlgebraicFPP.OrthogonalAxisInclusion
import AlgebraicFPP.OrientedFullCartan

/-! Restriction of the full Cartan to a supported plane, with both signs. -/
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

local notation "b₁" => Basis.ofEquivFun
  (signatureChosenCompactCartanEquiv (Fin ε) (Fin r) (Fin δ) (Fin t) P₁ D₁ hθ₁ hD₁)
local notation "v₀" => signatureOriginalFullCartanBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD
local notation "c₀" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD

theorem tail_cartan_axis
  (e : (ℂ ⊗[ℝ] l₀) ≃ₗ⁅ℂ⁆ (U))
  (L : ((ℂ ⊗[ℝ] l₀) × (L₂)) ≃ₗ⁅ℂ⁆ Q.l)
  (hL : ∀ x y, (L (x,y)).val = (e x).val + y.val)
  (hM : ∀ x, ((φ) (e x).val).val.submatrix (j₀) (j₀) = ((ψ) x).val)
  {T : PositiveCartan (ℂ ⊗[ℝ] l₀)} (F : CartanFactor Q T L)
  (i : Fin r ⊕ Fin t) :
    ∃ H : T.h, H.val = ((b₁) i).val.val ∧
      F.inclusion H = (v₀) (.inl (tailSlots hr ht i)) := by
  let X := (v₀) (.inl (tailSlots hr ht i))
  let z := LieSubalgebra.inclusion Q.cartan_le_levi X
  have hm : ((φ) z.val).val = Matrix.diagonal
      (@signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)
        (Pi.single (tailSlots hr ht i) 1)) := by
    change ((φ) X.val).val = _
    rw [show X.val = ((b₀) (tailSlots hr ht i)).val.val from
      signature_full_axis_compact (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD _]
    exact signature_axis_diagonal P hθ D hD _
  have ht' := tailSlots_extends (ε := ε) (δ := δ) hr ht i
  have hz := second_zero_of_supported (φ) (X₀) (j₀) e L hL z (by rw [hm]; exact ht'.support)
  refine ⟨F.projection X,?_,F.retract_first X hz⟩
  rw [F.project_eq]
  apply (ψ).injective
  apply Subtype.ext
  change ((ψ) (L.symm z).1).val = ((ψ) ((b₁) i).val.val).val
  rw [← hM,first_submatrix (φ) (X₀) (j₀) e L hL,hm,signature_axis_diagonal P₁ hθ₁ D₁ hD₁]
  exact Matrix.ext fun j k ↦ ht'.entry j k

#print axioms tail_cartan_axis
end ClassicalFPP.SectionSix
