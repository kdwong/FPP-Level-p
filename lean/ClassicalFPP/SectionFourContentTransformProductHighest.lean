import ClassicalFPP.SectionFourContentTransformSelectedWeights
import ClassicalFPP.SectionFourGradedProductHighest
import ClassicalFPP.SectionFourOriginalUnitaryProductHighest

/-! Exact highest weights for one signed-level factor of a transformed Levi. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)
  (C : BottomLayerCartan (originalNativeCompactWeightData n)
    (contentTransformParabolic n μ hμ F hmono hodd hs))
  (a : ℝ) (ha : 0 < a)
local notation "c" => F ∘ signedContent μ
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "r" => (contentLocalComplementSet c a).card
local notation "Axes" => contentLocalProductAxes c a ha
local notation "A₁" => compactLeviCoordinateAlgebra (p + q) (c ∘ (Axes).symm ∘ Sum.inl)
local notation "A₂" => compactLeviCoordinateAlgebra r (c ∘ (Axes).symm ∘ Sum.inr)
local notation "Φ" => contentLocalProductComplexHopfEquiv c a ha
local notation "ζ" => contentTransformTwistedWeight n μ hμ F hmono hodd hs C
local notation "η" => (fun i : Fin r ↦ originalNativeCompactWeightCoordinates n (ζ μ) ((Axes).symm (.inr i)))

/-- The actual factor highest weight and the prescribed spectator vector
give the exact original transformed-Levi highest weight. -/
theorem contentTransformUnitaryProduct_highest
    (ν : Fin n → ℤ) (κ₀ : UnitaryWeight p q)
    (hlocal : contentLocalTwistedWeight c a ν = κ₀)
    (hout : ∀ i, |c i| ≠ a → ν i = μ i)
    (τ : CompactType A₁) (σ : CompactType A₂) (θ : CompactType (A₁ ⊗[ℝ] A₂))
    (hθ : IsRationalProductCompactType τ σ θ)
    (hτ : (contentLocalNativeUnitaryCompactCoordinates c a ha).HasHighestWeight τ κ₀)
    (w : Fin σ.dim → ℂ)
    (hw : OriginalNativeMatrixHighestVector (c ∘ (Axes).symm ∘ Sum.inr) σ.action (η) w) :
    C.IsLeviHighestWeight (originalContentLocalProductLeviType c a ha θ) (ζ ν) := by
  letI := productRationalTensor τ.action σ.action
  letI := θ.action
  obtain ⟨G, hG⟩ := hθ
  apply originalAdaptedCartan_contentLocal_unitary_highest n μ hμ c hs
    (originalContentTransform_adapted n μ hμ F hmono hodd) C a ha τ σ
    (originalContentLocalProductLeviType c a ha θ) (ζ ν) κ₀ (η) hτ
    ?_ ?_ ?_ w hw G.toLinearMap hG.1 ?_
  · intro i
    simpa only [hlocal] using
      contentTransformTwistedWeight_top_coordinate n μ hμ F hmono hodd hs C a ha ν i
  · intro i
    simpa only [hlocal] using
      contentTransformTwistedWeight_bottom_coordinate n μ hμ F hmono hodd hs C a ha ν i
  · exact contentTransformTwistedWeight_complement_coordinates n μ hμ F hmono hodd hs C a ha ν μ hout
  · letI : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)
        ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin σ.dim → ℂ)) :=
      corestrictRationalComodule (Φ).symm.toBialgHom.toCoalgHom (productRationalTensor τ.action σ.action)
    letI : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c) (Fin θ.dim → ℂ) :=
      corestrictRationalComodule (Φ).symm.toBialgHom.toCoalgHom θ.action
    exact (corestrictHom (Φ).symm.toBialgHom.toCoalgHom G).map_coact

/-- A unitary directional change gives precisely the change on its two
original axes, while retaining the same spectator highest vector. -/
theorem contentTransformUnitaryProduct_directional_highest
    (ν : Fin n → ℤ) (κ₀ : UnitaryWeight p q)
    (hlocal : contentLocalTwistedWeight c a ν = κ₀)
    (hout : ∀ i, |c i| ≠ a → ν i = μ i)
    (ε : UnitaryDirection) (i : Fin p) (j : Fin q)
    (τ : CompactType A₁) (σ : CompactType A₂) (θ : CompactType (A₁ ⊗[ℝ] A₂))
    (hθ : IsRationalProductCompactType τ σ θ)
    (hτ : (contentLocalNativeUnitaryCompactCoordinates c a ha).HasHighestWeight τ (κ₀.shift ε i j))
    (w : Fin σ.dim → ℂ)
    (hw : OriginalNativeMatrixHighestVector (c ∘ (Axes).symm ∘ Sum.inr) σ.action (η) w) :
    C.IsLeviHighestWeight (originalContentLocalProductLeviType c a ha θ)
      (ζ (unfoldedDirectionalWeight ν ε (contentLevelIndex c a i) (contentNegativeLevelIndex c a j))) := by
  let ν₁ := unfoldedDirectionalWeight ν ε (contentLevelIndex c a i) (contentNegativeLevelIndex c a j)
  have hlocal₁ : contentLocalTwistedWeight c a ν₁ = κ₀.shift ε i j := by
    simpa only [hlocal] using contentLocalTwistedWeight_directional c a ha ν ε i j
  exact contentTransformUnitaryProduct_highest n μ hμ F hmono hodd hs C a ha ν₁ (κ₀.shift ε i j)
    hlocal₁ (fun k hk ↦ (unfoldedDirectionalWeight_outside_local_level c a ha ν ε i j k hk).trans
      (hout k hk)) τ σ θ hθ hτ w hw

end ClassicalFPP.SectionFour
