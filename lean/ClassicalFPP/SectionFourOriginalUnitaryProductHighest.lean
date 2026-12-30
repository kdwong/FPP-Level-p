import ClassicalFPP.SectionFourOriginalContentLocalHighest
import ClassicalFPP.SectionFourOriginalLocalWeightCoordinates
import ClassicalFPP.SectionFourOriginalProductHighestFactors

/-! Exact original twisted highest weights of actual rational compact
product types on a selected signed-content factor. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 2048
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

section ProductType

variable {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a)
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "r" => (contentLocalComplementSet c a).card
local notation "E" => contentLocalProductAxes c a ha
local notation "A₁" => compactLeviCoordinateAlgebra (p + q) (c ∘ (E).symm ∘ Sum.inl)
local notation "A₂" => compactLeviCoordinateAlgebra r (c ∘ (E).symm ∘ Sum.inr)

/-- The actual original compact Levi type obtained from the rational
product type through the canonical compact product equivalence. -/
def originalContentLocalProductLeviType (θ : CompactType (A₁ ⊗[ℝ] A₂)) :
    LeviCompactType (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c) :=
  let Φ := contentLocalProductComplexHopfEquiv c a ha
  let θ' := corestrictCompactType Φ.symm.toBialgHom.toCoalgHom Φ.symm.injective θ
  ⟨θ'.dim, θ'.action, θ'.simple⟩

local notation "Φ" => contentLocalProductComplexHopfEquiv c a ha

theorem originalContentLocalProductLeviType_isotypic
    {V : Type} [AddCommGroup V] [Module ℂ V] (θ : CompactType (A₁ ⊗[ℝ] A₂))
    (ρ : RationalRepresentation (compactLeviCoordinateAlgebra n c) V) :
    (originalContentLocalProductLeviType c a ha θ).isotypic ρ =
      θ.isotypic (corestrictRationalComodule (Φ).toBialgHom.toCoalgHom ρ) := by
  change (corestrictCompactType (Φ).symm.toBialgHom.toCoalgHom (Φ).symm.injective θ).isotypic ρ = _
  simpa only [corestrictRationalComodule_equiv_cancel] using
    compactType_isotypic_corestrict_eq (Φ).symm.toBialgHom.toCoalgHom (Φ).symm.injective θ
      (corestrictRationalComodule (Φ).toBialgHom.toCoalgHom ρ)

theorem originalContentLocalProductLeviType_occurs
    {V : Type} [AddCommGroup V] [Module ℂ V] (θ : CompactType (A₁ ⊗[ℝ] A₂))
    (ρ : RationalRepresentation (compactLeviCoordinateAlgebra n c) V) :
    (originalContentLocalProductLeviType c a ha θ).Occurs ρ ↔
      θ.Occurs (corestrictRationalComodule (Φ).toBialgHom.toCoalgHom ρ) := by
  change (corestrictCompactType (Φ).symm.toBialgHom.toCoalgHom (Φ).symm.injective θ).Occurs ρ ↔ _
  simpa only [corestrictRationalComodule_equiv_cancel] using
    compactType_occurs_corestrict_iff (Φ).symm.toBialgHom.toCoalgHom (Φ).symm.injective θ
      (corestrictRationalComodule (Φ).toBialgHom.toCoalgHom ρ)

end ProductType

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (C : BottomLayerCartan (originalNativeCompactWeightData n)
    (originalContentParabolic n μ hμ hc))

local notation "c" => signedContent μ
local notation "ψ" => originalNativeCompactWeightCoordinates n
local notation "ζ" => originalContentTwistedWeight n μ hμ hc C

section Local

variable (a : ℝ) (ha : 0 < a)
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "r" => (contentLocalComplementSet c a).card
local notation "E" => contentLocalProductAxes c a ha
local notation "A₁" => compactLeviCoordinateAlgebra (p + q) (c ∘ (E).symm ∘ Sum.inl)
local notation "A₂" => compactLeviCoordinateAlgebra r (c ∘ (E).symm ∘ Sum.inr)
local notation "η" => (fun i : Fin r ↦ ψ (ζ μ) ((E).symm (.inr i)))

/-- An actual unitary factor highest weight and the fixed spectator
highest vector determine the prescribed highest weight of the same
original compact Levi product type. The original ambient row may be
changed arbitrarily on the selected two content fibres. -/
theorem originalUnitaryProduct_highest
    (ν : Fin n → ℤ) (κ₀ : UnitaryWeight p q)
    (hlocal : contentLocalTwistedWeight c a ν = κ₀)
    (hout : ∀ i, |c i| ≠ a → ν i = μ i)
    (τ : CompactType A₁) (σ : CompactType A₂) (θ : CompactType (A₁ ⊗[ℝ] A₂))
    (hθ : IsRationalProductCompactType τ σ θ)
    (hτ : (contentLocalNativeUnitaryCompactCoordinates c a ha).HasHighestWeight τ κ₀)
    (w : Fin σ.dim → ℂ)
    (hw : OriginalNativeMatrixHighestVector (c ∘ (E).symm ∘ Sum.inr) σ.action (η) w) :
    C.IsLeviHighestWeight (originalContentLocalProductLeviType c a ha θ) (ζ ν) := by
  letI := productRationalTensor τ.action σ.action
  letI := θ.action
  obtain ⟨F, hF⟩ := hθ
  let Φ := contentLocalProductComplexHopfEquiv c a ha
  letI : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)
      ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin σ.dim → ℂ)) :=
    transportedProductRationalTensor τ.action σ.action Φ.symm.toBialgHom
  letI : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)
      (Fin θ.dim → ℂ) := (originalContentLocalProductLeviType c a ha θ).action
  apply originalContentCartan_contentLocal_unitary_highest n μ hμ hc C a ha τ σ
    (originalContentLocalProductLeviType c a ha θ) (ζ ν) κ₀ (η) hτ
    ?_ ?_ ?_ w hw F.toLinearMap hF.1 ?_
  · intro i
    simpa only [hlocal] using originalContentTwistedWeight_top_coordinate n μ hμ hc C a ha ν i
  · intro i
    simpa only [hlocal] using originalContentTwistedWeight_bottom_coordinate n μ hμ hc C a ha ν i
  · exact originalContentTwistedWeight_complement_coordinates n μ hμ hc C a ha ν μ hout
  · letI : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)
        ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin σ.dim → ℂ)) :=
      corestrictRationalComodule Φ.symm.toBialgHom.toCoalgHom
        (productRationalTensor τ.action σ.action)
    letI : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)
        (Fin θ.dim → ℂ) :=
      corestrictRationalComodule Φ.symm.toBialgHom.toCoalgHom θ.action
    exact (corestrictHom Φ.symm.toBialgHom.toCoalgHom F).map_coact

/-- A directional unitary highest weight gives the actual twisted
original compact Levi highest weight on the corresponding two original
axes, with the spectator highest weight unchanged. -/
theorem originalUnitaryProduct_directional_highest
    (ν : Fin n → ℤ) (κ₀ : UnitaryWeight p q)
    (hlocal : contentLocalTwistedWeight c a ν = κ₀)
    (hout : ∀ i, |c i| ≠ a → ν i = μ i)
    (ε : UnitaryDirection) (i : Fin p) (j : Fin q)
    (τ : CompactType A₁) (σ : CompactType A₂) (θ : CompactType (A₁ ⊗[ℝ] A₂))
    (hθ : IsRationalProductCompactType τ σ θ)
    (hτ : (contentLocalNativeUnitaryCompactCoordinates c a ha).HasHighestWeight τ (κ₀.shift ε i j))
    (w : Fin σ.dim → ℂ)
    (hw : OriginalNativeMatrixHighestVector (c ∘ (E).symm ∘ Sum.inr) σ.action (η) w) :
    C.IsLeviHighestWeight (originalContentLocalProductLeviType c a ha θ)
      (ζ (unfoldedDirectionalWeight ν ε (contentLevelIndex c a i) (contentNegativeLevelIndex c a j))) := by
  let ν₁ := unfoldedDirectionalWeight ν ε (contentLevelIndex c a i) (contentNegativeLevelIndex c a j)
  have hlocal₁ : contentLocalTwistedWeight c a ν₁ = κ₀.shift ε i j := by
    simpa only [hlocal] using contentLocalTwistedWeight_directional c a ha ν ε i j
  have hout₁ : ∀ k, |c k| ≠ a → ν₁ k = μ k := by
    intro k hk
    exact (unfoldedDirectionalWeight_outside_local_level c a ha ν ε i j k hk).trans (hout k hk)
  exact originalUnitaryProduct_highest n μ hμ hc C a ha ν₁ (κ₀.shift ε i j) hlocal₁ hout₁
    τ σ θ hθ hτ w hw

end Local
end ClassicalFPP.SectionFour
