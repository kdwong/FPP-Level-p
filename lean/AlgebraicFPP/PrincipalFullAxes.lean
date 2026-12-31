import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalCrossBlock
import AlgebraicFPP.PlaneTailAxes
import AlgebraicFPP.PlaneEqualCartan
import AlgebraicFPP.PlaneTailAxes
import AlgebraicFPP.PlaneFactorAxis
import AlgebraicFPP.OrthogonalAxisInclusion
import AlgebraicFPP.OrientedFullCartan

/-! Projection of every Cartan axis, including the unpaired axis. -/
set_option Elab.async false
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

variable {B₁ : Type} [CommRing B₁] [HopfAlgebra ℂ B₁]
  (Q₁ : ProperThetaStableParabolic P₁ B₁)
  (C₁ : BottomLayerCartan D₁ Q₁)


local notation "v₁" => signatureOriginalFullCartanBasis (Fin ε) (Fin r) (Fin δ) (Fin t)
  P₁ hθ₁ D₁ Q₁ C₁ hD₁
local notation "c₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin r) (Fin δ) (Fin t)
  P₁ hθ₁ D₁ Q₁ C₁ hD₁


theorem signature_full_tail
    (i : (Fin r ⊕ Fin t) ⊕ (Fin ε × Fin δ)) :
    let v := ((v₀) (Sum.map (tailSlots hr ht) id i)).val
    Supported (S₀) ((φ) v).val ∧
      ((φ) v).val.submatrix (j₀) (j₀) = ((ψ) ((v₁) i).val).val := by
  cases i with
  | inl i =>
    dsimp only [Sum.map_inl]
    rw [signature_full_axis_compact,signature_full_axis_compact,
      signature_axis_diagonal P hθ D hD,signature_axis_diagonal P₁ hθ₁ D₁ hD₁]
    have he := tailSlots_extends (ε := ε) (δ := δ) hr ht i
    exact ⟨he.support,Matrix.ext fun j k ↦ he.entry j k⟩
  | inr i =>
    dsimp only [Sum.map_inr,id]
    rw [signature_axis_unpaired,signature_axis_unpaired]
    exact ⟨unpaired_cross_support hr ht _,unpaired_cross_submatrix hr ht _⟩

#print axioms signature_full_tail
end ClassicalFPP.SectionSix
