import ClassicalFPP.SectionFourOriginalUnitaryProductHighest
import ClassicalFPP.SectionFourActualUnitaryProductWitness
import ClassicalFPP.SectionFourCompactLeviRealPoints
import ClassicalFPP.SectionFourContentLeviProductForm

/-! Actual original compact Levi types supplied by a unitary directional
witness and a fixed occurring spectator compact type. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups WithConv
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct Classical ComplexConjugate
open scoped ClassicalFPP.SectionFour.OriginalCompactLeviRealPoints

set_option maxHeartbeats 1600000
set_option maxRecDepth 2048
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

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

/-- A directional witness on the actual selected factor gives two
occurring actual original compact Levi types, with their exact highest
weights and opposite signs in their full original isotypic spaces.
The prescribed occurring spectator type is fixed in both products. -/
theorem originalUnitary_directional_witness_types
    (F : UnitarySignatureContext (P₁) p q)
    (hcompact : ∀ κ hκ, (contentLocalNativeUnitaryCompactCoordinates c a ha).HasHighestWeight
      (F.compactType κ hκ) κ)
    (Y : Representations.{0} (P₁)) (W : Representations.{0} (P₂))
    (HY : Y.InvariantHermitianForm F.conjugation)
    (HW : W.InvariantHermitianForm (originalGradedLeviPairConjugation r (c₂)))
    (hW : W.IsIrreducible) (hHW : HW.toForm ≠ 0)
    {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (ρ : RationalRepresentation (compactLeviCoordinateAlgebra n c) Z)
    (E : letI := productRationalTensor Y.coaction W.coaction
      letI := corestrictRationalComodule (C := Bfull) (D := Bprod) (Φ).toBialgHom.toCoalgHom ρ
      Hom ℂ (Bprod) (Y.V ⊗[ℂ] W.V) Z)
    (B : Z →ₗ⋆[ℂ] Z →ₗ[ℂ] ℂ)
    (hform : ∀ y w, B (E (y ⊗ₜ[ℂ] w)) (E (y ⊗ₜ[ℂ] w)) = HY.toForm y y * HW.toForm w w)
    (σ : CompactType A₂) (hσ : σ.Occurs W.coaction)
    (w : Fin σ.dim → ℂ) (hw : OriginalNativeMatrixHighestVector (c₂) σ.action (η) w)
    (ν : Fin n → ℤ) (hout : ∀ i, |c i| ≠ a → ν i = μ i)
    (ε : UnitaryDirection) (i : Fin p) (j : Fin q)
    (hpos : F.PositiveOnModule Y HY (contentLocalTwistedWeight c a ν))
    (hwit : F.DirectionalWitnessOnModule Y HY (contentLocalTwistedWeight c a ν) ε i j) :
    ∃ (hκ : (contentLocalTwistedWeight c a ν).IsDominantIntegral)
      (hshift : ((contentLocalTwistedWeight c a ν).shift ε i j).IsDominantIntegral)
      (θ₀ θ₁ : CompactType (A₁ ⊗[ℝ] A₂)),
      IsRationalProductCompactType (F.compactType (contentLocalTwistedWeight c a ν) hκ) σ θ₀ ∧
      IsRationalProductCompactType (F.compactType ((contentLocalTwistedWeight c a ν).shift ε i j) hshift) σ θ₁ ∧
      let τ₀ := originalContentLocalProductLeviType c a ha θ₀
      let τ₁ := originalContentLocalProductLeviType c a ha θ₁
      τ₀.Occurs ρ ∧ τ₁.Occurs ρ ∧
      C.IsLeviHighestWeight τ₀ (ζ ν) ∧
      C.IsLeviHighestWeight τ₁
        (ζ (unfoldedDirectionalWeight ν ε (contentLevelIndex c a i) (contentNegativeLevelIndex c a j))) ∧
      ∃ u v : Z, u ∈ τ₀.isotypic ρ ∧ v ∈ τ₁.isotypic ρ ∧
        (B u u).re * (B v v).re < 0 ∧ IndefiniteOn B (τ₀.isotypic ρ ⊔ τ₁.isotypic ρ) := by
  let δ := corestrictRationalComodule (C := Bfull) (D := Bprod) (Φ).toBialgHom.toCoalgHom ρ
  obtain ⟨hκ, hshift, θ₀, θ₁, hθ₀, hθ₁, ho₀, ho₁, u, v, hu, hv, hs, hi⟩ :=
    actualUnitary_product_directional_witness F Y W
      (originalGradedLeviPairConjugation r (c₂)) HY HW hW hHW
      (compactLeviRealPointHom (p + q) (c₁)) (compactLeviRealPointHom r (c₂))
      (compactLeviRealPointHom_separating (p + q) (c₁))
      (compactLeviRealPointHom_separating r (c₂))
      (continuous_compactLeviRealPointHom_evaluation r (c₂))
      (fun k ↦ compactLeviRealPointHom_fixed r (c₂) k)
      δ E B hform σ hσ (contentLocalTwistedWeight c a ν) ε i j hpos hwit
  have hH₀ := originalUnitaryProduct_highest n μ hμ hc C a ha ν
    (contentLocalTwistedWeight c a ν) rfl hout _ σ θ₀ hθ₀ (hcompact _ hκ) w hw
  have hH₁ := originalUnitaryProduct_directional_highest n μ hμ hc C a ha ν
    (contentLocalTwistedWeight c a ν) rfl hout ε i j _ σ θ₁ hθ₁ (hcompact _ hshift) w hw
  refine ⟨hκ, hshift, θ₀, θ₁, hθ₀, hθ₁,
    (originalContentLocalProductLeviType_occurs c a ha θ₀ ρ).mpr ho₀,
    (originalContentLocalProductLeviType_occurs c a ha θ₁ ρ).mpr ho₁,
    hH₀, hH₁, u, v, ?_, ?_, hs, ?_⟩
  · rw [originalContentLocalProductLeviType_isotypic]
    exact hu
  · rw [originalContentLocalProductLeviType_isotypic]
    exact hv
  · rw [originalContentLocalProductLeviType_isotypic, originalContentLocalProductLeviType_isotypic]
    exact hi

/-- The local compact-type correspondence follows from the supplied
standard unitary matrix realization in the actual native coordinates. -/
theorem contentLocal_unitary_highest_of_standard
    (F : UnitarySignatureContext (P₁) p q) (M : UnitaryMatrixCoordinates F)
    (hM : M.HasStandardCompactTypes)
    (hcoords : M.compact = contentLocalNativeUnitaryCompactCoordinates c a ha) :
    ∀ κ hκ, (contentLocalNativeUnitaryCompactCoordinates c a ha).HasHighestWeight
      (F.compactType κ hκ) κ := by
  intro κ hκ
  rw [← hcoords]
  exact hM.1 κ hκ

end ClassicalFPP.SectionFour
