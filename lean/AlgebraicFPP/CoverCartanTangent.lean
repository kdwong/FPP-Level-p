import AlgebraicFPP.ExteriorLine
import ClassicalFPP.SectionSevenCoverCartan

/-! The exterior compact character of a product covering. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ A₁ A₂ B g₀ g₁ : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  {C : BottomLayerCartan D Q}
  {P₁ : CartanPair A₁ g₁} {D₁ : CompactWeightData P₁}
  {φ : B →ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))}
  {r : D.h →ₗ[ℂ] D₁.h} {σ : CompactType A₂}

local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B
local notation "𝔨₀" => AlgebraicGroupLieAlgebra ℂ (Bprod)
local notation "pr₁" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₁)
  (B := Bprod) (productCoordinateInl A₁ A₂)
local notation "pr₂" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₂)
  (B := Bprod) (productCoordinateInr A₁ A₂)

namespace CoverCartan

/-- Lifting the compact Lie algebra through a product covering produces
the exterior highest line. Its weight vanishes on directions supported
entirely in the first factor. -/
theorem of_tangent (C : BottomLayerCartan D Q) (D₁ : CompactWeightData P₁)
    (r : D.h →ₗ[ℂ] D₁.h) (σ : CompactType A₂)
    (V : 𝔨 →ₗ⁅ℂ⁆ 𝔨₀) (hV : ∀ Y, coordinateTangentMap (A := B) (B := Bprod) φ (V Y) = Y)
    (hc : ∀ H, pr₁ (V (C.tangent H)) = P₁.compactTangentEquiv (r H).val)
    (hp : ∀ Y : 𝔨, Q.ambientPair.inclusion Y ∈
      (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl →
      ∃ y : positiveRootSubalgebra D₁.h D₁.positiveElement,
        pr₁ (V Y) = P₁.compactTangentEquiv y.val) :
    ∃ ξ, Nonempty (CoverCartan C D₁ φ r σ ξ) ∧
      ∀ H, pr₂ (V (C.tangent H)) = 0 → ξ H = 0 := by
  obtain ⟨ξ,F,hF⟩ := ExteriorCartan.from_lift (φ := φ) C σ V hV
  refine ⟨ξ,⟨⟨F.lift,F.lifts,?_,?_,F.v,F.nonzero,F.diagonal,F.upper⟩⟩,?_⟩
  · intro H
    rw [hF]
    exact hc H
  · intro Y hY
    rw [hF]
    exact hp Y hY
  intro H hz
  letI := σ.action
  let d₂ := lieAction (B := ℂ ⊗[ℝ] A₂) (Fin σ.dim → ℂ)
  have h : d₂ (pr₂ (F.lift (C.tangent H))) F.v = ξ H • F.v := F.diagonal H
  rw [hF,hz,map_zero] at h
  apply smul_left_injective ℂ F.nonzero
  change ξ H • F.v = (0 : ℂ) • F.v
  rw [zero_smul]
  exact h.symm

end CoverCartan

end ClassicalFPP.SectionSeven
