import AlgebraicFPP.OrthogonalCutFactor
import AlgebraicFPP.CartanPairFromGK

/-! The compact image of the first summand is exactly the fixed algebra. -/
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

variable {l : Type} [LieRing l] [LieAlgebra ℝ l] [FiniteDimensional ℝ l] [IsSemisimple ℝ l]
  (θ : l ≃ₗ⁅ℝ⁆ l) (e : (ℂ ⊗[ℝ] l) ≃ₗ⁅ℂ⁆ block φ s Q.grading.val)

local notation "𝔩" => ℂ ⊗[ℝ] l

include C K hP hk in
theorem compact_image (M : GKCoordinates (ℂ ⊗[ℝ] A₁) (𝔩))
    (hi : ∀ D, (e (M.inclusion D)).val = P.inclusion (coordinateTangentMap (restrict (U₁)) D))
    (he : ∀ x, (e (complexificationLieEquiv θ x)).val =
      complexificationLieEquiv P.theta (e x).val) (x : 𝔩) :
    x ∈ M.inclusion.range ↔ complexificationLieEquiv θ x = x := by
  have hf : (e x).val ∈ P.k ↔ complexificationLieEquiv θ x = x := by
    rw [cartan_compact_iff_complexTheta_fixed,← he]
    exact ⟨fun h ↦ e.injective (Subtype.ext h),fun h ↦ congrArg (fun y ↦ (e y).val) h⟩
  rw [← hf,← (show P.inclusion.range = P.k from P.range_eq_fixed)]
  constructor
  · rintro ⟨D,rfl⟩
    exact ⟨_,(hi D).symm⟩
  rintro ⟨D,hD⟩
  change P.inclusion D = (e x).val at hD
  have ht : D ∈ (U₁) := by
    change P.inclusion D ∈ (L₁)
    rw [hD]
    exact (e x).property
  obtain ⟨E,hE⟩ := (C.tangent_iff K hP hk D).mpr ht
  refine ⟨E,e.injective (Subtype.ext ?_)⟩
  change (e (M.inclusion E)).val = (e x).val
  rw [hi,hE,hD]

end OrthogonalCut

end ClassicalFPP.CompactFactor
