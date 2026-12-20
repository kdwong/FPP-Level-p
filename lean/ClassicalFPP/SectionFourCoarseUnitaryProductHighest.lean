import ClassicalFPP.SectionFourCoarseSelectedWeights
import ClassicalFPP.SectionFourGradedProductHighest
import ClassicalFPP.SectionFourOriginalUnitaryProductHighest

/-! Highest weights of actual compact products for the merged nonzero
content factor of the original coarse Levi. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct Classical

set_option maxHeartbeats 1600000
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (m : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp
private local instance (m : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin m) ℝ) :=
  isKilling_complexification

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (C : BottomLayerCartan (originalNativeCompactWeightData n) (coarseContentParabolic n μ hμ hc))

local notation "s" => signContentGrading (signedContent μ)
local notation "p" => (contentLevelIndexSet s 1).card
local notation "q" => (contentLevelIndexSet s (-1)).card
local notation "r" => (contentLocalComplementSet s 1).card
local notation "Axes" => contentLocalProductAxes s 1 zero_lt_one
local notation "A₁" => compactLeviCoordinateAlgebra (p + q) (s ∘ (Axes).symm ∘ Sum.inl)
local notation "A₂" => compactLeviCoordinateAlgebra r (s ∘ (Axes).symm ∘ Sum.inr)
local notation "Φ" => contentLocalProductComplexHopfEquiv s 1 zero_lt_one
local notation "ζ" => coarseContentTwistedWeight n μ hμ hc C
local notation "η" => (fun i : Fin r ↦ originalNativeCompactWeightCoordinates n (ζ μ) ((Axes).symm (.inr i)))

/-- The actual merged unitary highest weight and the retained spectator
highest vector determine the exact original coarse Levi highest weight. -/
theorem coarseUnitaryProduct_highest
    (ν : Fin n → ℤ) (κ₀ : UnitaryWeight p q)
    (hlocal : contentLocalTwistedWeight s 1 ν = κ₀)
    (hout : ∀ i, |s i| ≠ 1 → ν i = μ i)
    (τ : CompactType A₁) (σ : CompactType A₂) (θ : CompactType (A₁ ⊗[ℝ] A₂))
    (hθ : IsRationalProductCompactType τ σ θ)
    (hτ : (contentLocalNativeUnitaryCompactCoordinates s 1 zero_lt_one).HasHighestWeight τ κ₀)
    (w : Fin σ.dim → ℂ)
    (hw : OriginalNativeMatrixHighestVector (s ∘ (Axes).symm ∘ Sum.inr) σ.action (η) w) :
    C.IsLeviHighestWeight (originalContentLocalProductLeviType s 1 zero_lt_one θ) (ζ ν) := by
  letI := productRationalTensor τ.action σ.action
  letI := θ.action
  obtain ⟨F, hF⟩ := hθ
  apply originalAdaptedCartan_contentLocal_unitary_highest n μ hμ s
    (signContentGrading_ne_zero _ hc) (originalCoarseContentGrading_adapted n μ hμ) C
    1 zero_lt_one τ σ (originalContentLocalProductLeviType s 1 zero_lt_one θ)
    (ζ ν) κ₀ (η) hτ ?_ ?_ ?_ w hw F.toLinearMap hF.1 ?_
  · intro i
    simpa only [hlocal] using coarseContentTwistedWeight_top_coordinate n μ hμ hc C ν i
  · intro i
    simpa only [hlocal] using coarseContentTwistedWeight_bottom_coordinate n μ hμ hc C ν i
  · exact coarseContentTwistedWeight_complement_coordinates n μ hμ hc C ν hout
  · letI : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n s)
        ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin σ.dim → ℂ)) :=
      corestrictRationalComodule (Φ).symm.toBialgHom.toCoalgHom
        (productRationalTensor τ.action σ.action)
    letI : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n s)
        (Fin θ.dim → ℂ) :=
      corestrictRationalComodule (Φ).symm.toBialgHom.toCoalgHom θ.action
    exact (corestrictHom (Φ).symm.toBialgHom.toCoalgHom F).map_coact

/-- A directional change in the merged unitary factor gives the exact
twisted weight on its two original axes, with spectator weight fixed. -/
theorem coarseUnitaryProduct_directional_highest
    (ν : Fin n → ℤ) (κ₀ : UnitaryWeight p q)
    (hlocal : contentLocalTwistedWeight s 1 ν = κ₀)
    (hout : ∀ i, |s i| ≠ 1 → ν i = μ i)
    (ε : UnitaryDirection) (i : Fin p) (j : Fin q)
    (τ : CompactType A₁) (σ : CompactType A₂) (θ : CompactType (A₁ ⊗[ℝ] A₂))
    (hθ : IsRationalProductCompactType τ σ θ)
    (hτ : (contentLocalNativeUnitaryCompactCoordinates s 1 zero_lt_one).HasHighestWeight τ (κ₀.shift ε i j))
    (w : Fin σ.dim → ℂ)
    (hw : OriginalNativeMatrixHighestVector (s ∘ (Axes).symm ∘ Sum.inr) σ.action (η) w) :
    C.IsLeviHighestWeight (originalContentLocalProductLeviType s 1 zero_lt_one θ)
      (ζ (unfoldedDirectionalWeight ν ε (contentLevelIndex s 1 i) (contentNegativeLevelIndex s 1 j))) := by
  let ν₁ := unfoldedDirectionalWeight ν ε (contentLevelIndex s 1 i) (contentNegativeLevelIndex s 1 j)
  have hlocal₁ : contentLocalTwistedWeight s 1 ν₁ = κ₀.shift ε i j := by
    simpa only [hlocal] using contentLocalTwistedWeight_directional s 1 zero_lt_one ν ε i j
  have hout₁ : ∀ k, |s k| ≠ 1 → ν₁ k = μ k := fun k hk ↦
    (unfoldedDirectionalWeight_outside_local_level s 1 zero_lt_one ν ε i j k hk).trans (hout k hk)
  exact coarseUnitaryProduct_highest n μ hμ hc C ν₁ (κ₀.shift ε i j) hlocal₁ hout₁
    τ σ θ hθ hτ w hw

end ClassicalFPP.SectionFour
