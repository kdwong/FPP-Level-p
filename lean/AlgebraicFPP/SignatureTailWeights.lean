import AlgebraicFPP.SignatureTailProjection
import AlgebraicFPP.SignatureTailTorus
import AlgebraicFPP.SignatureTailProduct
import AlgebraicFPP.OrthogonalCompactNorm

/-! The compact weights on the retained real orthogonal group. -/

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
open CompactFactor
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD

local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "X₀" => Q.grading.val

open SectionSeven
variable {r t : ℕ} (hr : r ≤ a) (ht : t ≤ b)
local notation "l₀" => SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "j₀" => tailAxes (ε := ε) (δ := δ) hr ht
local notation "S₀" => Set.range (j₀)
local notation "ψ" => signaturePairedComplexificationEquiv (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "θ₁" => signatureRealCartan (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "U" => block (φ) (S₀) (X₀)
local notation "U₁" => summandTangents Q (φ) (S₀)
local notation "A₁" => coordinate (U₁)
open CategoryTheory Langlands.LinearAlgebraicGroups SectionFour
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [IsKilling ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [Nonempty (OrthogonalCompactIndex (Fin ε) (Fin r) (Fin δ) (Fin t))]
local notation "π₁" => CompactFactor.restrict (U₁)

open SectionEight

/-- The real factor on the last rotation planes admits the standard compact
positive system and the restricted spin torus. Its projection on the compact
Cartan is the restriction of the two signed coordinate rows. -/
theorem signature_tail_weights (s : PlaneSigns a b ε δ)
    (K : ABPTV.CompactRealization A₀) (R : SpinTorus D (Basis.ofEquivFun (coords)))
    (P₁ : CartanPair (A₁) (l₀)) [P₁.pairCoordinates.Presentation]
    (hθ₁ : P₁.theta = (θ₁)) (e : (ℂ ⊗[ℝ] l₀) ≃ₗ⁅ℂ⁆ (U))
    (hj : ∀ X, (e (P₁.inclusion X)).val = P.inclusion (coordinateTangentMap (π₁) X))
    (hM : ∀ x, ((φ) (e x).val).val.submatrix (j₀) (j₀) = ((ψ) x).val) :
    ∃ (D₁ : CompactWeightData P₁)
      (hD₁ : D₁.h = signatureStandardCompactCartan (Fin ε) (Fin r) (Fin δ) (Fin t) P₁)
      (p : D.h →ₗ[ℂ] D₁.h),
      D₁.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P₁ D₁ hθ₁ hD₁ ∧
      D₁.HasKillingNorm ∧
      Nonempty (SpinTorus D₁ (Basis.ofEquivFun
        (signatureChosenCompactCartanEquiv (Fin ε) (Fin r) (Fin δ) (Fin t) P₁ D₁ hθ₁ hD₁))) ∧
      TailProjection (s.basis (basis₀)) ((s.tail hr ht).basis
        (signatureChosenCompactDualBasis (Fin ε) (Fin r) (Fin δ) (Fin t) P₁ D₁ hθ₁ hD₁)) p hr ht ∧
      ∀ H : D.h, ((φ) H.val.val).val.submatrix (j₀) (j₀) = ((ψ) (p H).val.val).val := by
  obtain ⟨D₁,hD₁,hpos,hN⟩ := signature_compact_weights (Fin ε) (Fin δ) P₁ hθ₁
    (compact K (U₁)).algebraicPoints (generated_connected (U₁))
  refine ⟨D₁,hD₁,signatureTailProjection P hr ht P₁ hθ D hD hθ₁ D₁ hD₁,hpos,hN,?_,
    signatureTailProjection_tail P hr ht P₁ hθ D hD hθ₁ D₁ hD₁ s,
    signatureTailProjection_matrix P hr ht P₁ hθ D hD hθ₁ D₁ hD₁⟩
  apply signature_torus_on_tail P hr ht P₁ hθ D hD hθ₁ D₁ hD₁ R (π₁) (restrict_surjective (U₁))
  · intro Y
    rw [← hj]
    exact (e (P₁.inclusion Y)).property.1
  intro Y
  rw [← hj]
  exact hM _

end ClassicalFPP.SectionSix
