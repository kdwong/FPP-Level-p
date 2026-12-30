import AlgebraicFPP.OrthogonalCutTangents
import AlgebraicFPP.GeneratedPair

/-! The actual algebraic pair attached to a supported ideal of the Levi. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J] {o : J → J}
  {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {F : Type} [CommRing F] [HopfAlgebra ℂ F] {Q : ProperThetaStableParabolic P F}
  {φ : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)}
  {s : Set J}
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "H" => ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "σ" => complexificationConjugation g

open ABPTV
namespace OrthogonalCut
local notation "U₁" => summandTangents Q φ s
local notation "U₂" => summandTangents Q φ sᶜ
local notation "L₁" => block φ s (H)
local notation "L₂" => block φ sᶜ (H)
local notation "A₁" => coordinate (U₁)
local notation "A₂" => coordinate (U₂)

variable (C : OrthogonalCut Q φ s)
  [P.pairCoordinates.Presentation] (K : CompactRealization A)
  (hP : P.AdjointDefinedOverReal)
  (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

include C K hP hk in
/-- The algebraic pair on a supported summand, with its actual compact
subgroup of the original covering group. -/
theorem factor :
    ∃ (M : GKCoordinates (ℂ ⊗[ℝ] A₁) (L₁)) (_ : M.Presentation) (γ : PairConjugation M),
      (∀ D, (M.inclusion D).val = P.inclusion (coordinateTangentMap (restrict (U₁)) D)) ∧
        γ.coordinate = CoordinateConjugation.complexification (A₁) ∧
        ∀ X, (γ.lie X).val = σ X.val := by
  exact generated_pair K (P.pairCoordinatesConjugation hP) (U₁) (L₁) rfl
    (fun D ↦ (C.tangent_iff K hP hk _).mp ⟨D,rfl⟩) C.real_block

variable [Q.ambientPair.Presentation]

theorem levi_inclusion (Q : ProperThetaStableParabolic P F) (Y : AlgebraicGroupLieAlgebra ℂ F) :
    (Q.leviPair.inclusion Y).val = P.inclusion (coordinateTangentMap Q.restriction Y) := by
  have he : coordinateTangentMap Q.restriction Y = Q.compactInclusion Y :=
    tangentFunctional_injective
      ((coordinateTangentMap_functional Q.restriction Y).trans (Q.compact_differential Y).symm)
  rw [he]
  exact (LieHom.congr_fun Q.levi_inclusion Y).trans (LieHom.congr_fun Q.ambient_inclusion Y)

theorem levi_factor_inclusion (a : LeviMap Q.restriction (U₁))
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁)) :
    (Q.leviPair.inclusion (coordinateTangentMap a.hom D)).val =
      P.inclusion (coordinateTangentMap (restrict (U₁)) D) := by
  rw [levi_inclusion,a.tangent]

end OrthogonalCut

end ClassicalFPP.CompactFactor
