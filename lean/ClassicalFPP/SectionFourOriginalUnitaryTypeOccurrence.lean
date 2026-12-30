import ClassicalFPP.SectionFourOriginalUnitaryProductHighest
import ClassicalFPP.SectionFourCompactLeviRealPoints
import ClassicalFPP.SectionFourOriginalGradedCompact
import ClassicalFPP.ProductRationalOccurrences

/-! Occurrence of the prescribed original compact Levi type obtained
from an occurring unitary factor type and the fixed spectator type. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups WithConv
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct Classical

set_option maxHeartbeats 1200000
set_option maxRecDepth 2048
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

section ProductOccurrence

variable {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a)
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "r" => (contentLocalComplementSet c a).card
local notation "Axes" => contentLocalProductAxes c a ha
local notation "c₁" => c ∘ (Axes).symm ∘ Sum.inl
local notation "c₂" => c ∘ (Axes).symm ∘ Sum.inr
local notation "A₁" => compactLeviCoordinateAlgebra (p + q) (c₁)
local notation "A₂" => compactLeviCoordinateAlgebra r (c₂)
local notation "Φ" => contentLocalProductComplexHopfEquiv c a ha

/-- Occurrence of both factor types gives occurrence of their original compact Levi type. -/
theorem originalContentLocalProductLeviType_occurs_of_factors
    {U W : Type*} {V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V] [Module ℂ V]
    (d₁ : RationalRepresentation A₁ U) (d₂ : RationalRepresentation A₂ W)
    (ρ : RationalRepresentation (compactLeviCoordinateAlgebra n c) V)
    (E : letI := productRationalTensor d₁ d₂
      letI := corestrictRationalComodule
        (C := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)
        (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (Φ).toBialgHom.toCoalgHom ρ
      Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (U ⊗[ℂ] W) V) (hE : Function.Injective E)
    (τ : CompactType A₁) (σ : CompactType A₂) (hτ : τ.Occurs d₁) (hσ : σ.Occurs d₂) :
    ∃ θ : CompactType (A₁ ⊗[ℝ] A₂), IsRationalProductCompactType τ σ θ ∧
      (originalContentLocalProductLeviType c a ha θ).Occurs ρ := by
  let δ := corestrictRationalComodule
    (C := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)
    (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (Φ).toBialgHom.toCoalgHom ρ
  obtain ⟨θ, hθ⟩ := exists_rationalProductCompactType
    (compactLeviRealPointHom (p + q) (c₁)) (compactLeviRealPointHom r (c₂))
    (compactLeviRealPointHom_separating (p + q) (c₁))
    (compactLeviRealPointHom_separating r (c₂)) τ σ
  have hprod : θ.Occurs (productRationalTensor d₁ d₂) := by
    letI := productRationalTensor τ.action σ.action
    letI := θ.action
    obtain ⟨f, hf⟩ := hθ
    exact (occurs_productRationalTensor_iff
      (compactLeviRealPointHom (p + q) (c₁)) (compactLeviRealPointHom r (c₂))
      (compactLeviRealPointHom_separating (p + q) (c₁))
      (compactLeviRealPointHom_separating r (c₂)) τ σ θ f hf d₁ d₂).mpr ⟨hτ, hσ⟩
  exact ⟨θ, hθ, (originalContentLocalProductLeviType_occurs c a ha θ ρ).mpr
    (compactType_occurs_rationalHom (productRationalTensor d₁ d₂) δ E hE θ hprod)⟩

end ProductOccurrence

private local instance (m : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp
private local instance (m : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin m) ℝ) :=
  isKilling_complexification

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (C : BottomLayerCartan (originalNativeCompactWeightData n)
    (originalContentParabolic n μ hμ hc)) (a : ℝ) (ha : 0 < a)

local notation "c" => signedContent μ
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "r" => (contentLocalComplementSet c a).card
local notation "Axes" => contentLocalProductAxes c a ha
local notation "c₁" => c ∘ (Axes).symm ∘ Sum.inl
local notation "c₂" => c ∘ (Axes).symm ∘ Sum.inr
local notation "A₁" => compactLeviCoordinateAlgebra (p + q) (c₁)
local notation "A₂" => compactLeviCoordinateAlgebra r (c₂)
local notation "P₁" => originalGradedLeviPair (p + q) (c₁)
local notation "P₂" => originalGradedLeviPair r (c₂)
local notation "Bfull" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c
local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "Φ" => contentLocalProductComplexHopfEquiv c a ha
local notation "ζ" => originalContentTwistedWeight n μ hμ hc C
local notation "η" => (fun i : Fin r ↦ originalNativeCompactWeightCoordinates n (ζ μ) ((Axes).symm (.inr i)))

/-- Occurrence of the prescribed factor type and the fixed spectator
type gives an occurring actual original compact Levi type with the
exact prescribed twisted highest weight. -/
theorem originalUnitary_type_occurrence
    (Y : Representations.{0} (P₁)) (W : Representations.{0} (P₂))
    {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (ρ : RationalRepresentation (compactLeviCoordinateAlgebra n c) Z)
    (E : letI := productRationalTensor Y.coaction W.coaction
      letI := corestrictRationalComodule (C := Bfull) (D := Bprod) (Φ).toBialgHom.toCoalgHom ρ
      Hom ℂ (Bprod) (Y.V ⊗[ℂ] W.V) Z) (hE : Function.Injective E)
    (ν : Fin n → ℤ) (κ : UnitaryWeight p q)
    (hlocal : contentLocalTwistedWeight c a ν = κ)
    (hout : ∀ i, |c i| ≠ a → ν i = μ i)
    (τ : CompactType A₁)
    (hτ : (contentLocalNativeUnitaryCompactCoordinates c a ha).HasHighestWeight τ κ)
    (hτocc : τ.Occurs Y.coaction)
    (σ : CompactType A₂) (hσocc : σ.Occurs W.coaction)
    (w : Fin σ.dim → ℂ) (hw : OriginalNativeMatrixHighestVector (c₂) σ.action (η) w) :
    ∃ θ : CompactType (A₁ ⊗[ℝ] A₂), IsRationalProductCompactType τ σ θ ∧
      (originalContentLocalProductLeviType c a ha θ).Occurs ρ ∧
      C.IsLeviHighestWeight (originalContentLocalProductLeviType c a ha θ) (ζ ν) := by
  obtain ⟨θ, hθ, horiginal⟩ := originalContentLocalProductLeviType_occurs_of_factors
    c a ha Y.coaction W.coaction ρ E hE τ σ hτocc hσocc
  exact ⟨θ, hθ, horiginal,
    originalUnitaryProduct_highest n μ hμ hc C a ha ν κ hlocal hout τ σ θ hθ hτ w hw⟩

end ClassicalFPP.SectionFour
