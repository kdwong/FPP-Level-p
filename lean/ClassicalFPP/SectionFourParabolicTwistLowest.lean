import ClassicalFPP.SectionFourParabolicCharacterHighest

/-! Lowest compact types under a character twist with constant cross terms. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private theorem parabolic_norm_shift_le_iff
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (B : LinearMap.BilinForm ℝ W) (hB : B.IsSymm) (a b r κ : W)
    (he : B κ a = B κ b) :
    B (a + κ + r) (a + κ + r) ≤ B (b + κ + r) (b + κ + r) ↔
      B (a + r) (a + r) ≤ B (b + r) (b + r) := by
  simp only [map_add, LinearMap.add_apply]
  rw [hB.eq a κ, hB.eq b κ, he]
  constructor <;> intro h <;> linarith

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (χ : PairCharacter Q.leviPair) (Z : Representations.{u} Q.leviPair)

local notation "κ" => parabolicCharacterWeight C χ

/-- A character twist identifies lowest compact Levi types whenever its
bilinear cross term is constant on the occurring highest weights.
The equivalence retains all ties for the minimum of the Levi norm. -/
theorem parabolicCharacter_lowest_iff
    (hpos : positiveRootSubalgebra D.h D.positiveElement ≤ Q.q.comap P.k.incl)
    (hcross : ∀ (τ σ : LeviCompactType B) (ξ η : C.Weight),
      τ.Occurs Z.coaction → σ.Occurs Z.coaction →
      C.IsLeviHighestWeight τ ξ → C.IsLeviHighestWeight σ η →
      D.weightForm κ ξ = D.weightForm κ η)
    (τ : LeviCompactType B) (ξ : C.Weight) :
    C.IsLeviLowest (pairCharacterTwist χ Z) (characterTwistLeviType χ.value τ) (ξ + κ) ↔
      C.IsLeviLowest Z τ ξ := by
  have hocc (δ : LeviCompactType B) :
      (characterTwistLeviType χ.value δ).Occurs (pairCharacterTwist χ Z).coaction ↔
      δ.Occurs Z.coaction := by
    rw [pairCharacterTwist_coaction]
    exact characterTwistLeviType_occurs_iff χ.value δ Z.coaction
  constructor
  · intro hlow
    have hτ := (hocc τ).mp hlow.1
    have hξ := (parabolicCharacter_highestWeight_iff C hpos χ τ ξ).mp hlow.2.1
    refine ⟨hτ, hξ, ?_⟩
    intro σ η hσ hη
    have hcompare := hlow.2.2 (characterTwistLeviType χ.value σ) (η + κ)
      ((hocc σ).mpr hσ)
      ((parabolicCharacter_highestWeight_iff C hpos χ σ η).mpr hη)
    exact (parabolic_norm_shift_le_iff D.weightForm D.symmetric ξ η
      (2 • C.leviRhoCompact) κ (hcross τ σ ξ η hτ hσ hξ hη)).mp hcompare
  · intro hlow
    refine ⟨(hocc τ).mpr hlow.1,
      (parabolicCharacter_highestWeight_iff C hpos χ τ ξ).mpr hlow.2.1, ?_⟩
    intro ρ ζ hρ hζ
    let σ := characterTwistLeviType χ.value⁻¹ ρ
    let η := ζ - κ
    have he : characterTwistLeviType χ.value σ = ρ := characterTwistLeviType_cancel χ.value ρ
    have hηκ : η + κ = ζ := sub_add_cancel ζ κ
    have hσ : σ.Occurs Z.coaction :=
      (hocc σ).mp (he.symm ▸ hρ)
    have hη : C.IsLeviHighestWeight σ η :=
      (parabolicCharacter_highestWeight_iff C hpos χ σ η).mp (he.symm ▸ hηκ.symm ▸ hζ)
    exact hηκ ▸ (parabolic_norm_shift_le_iff D.weightForm D.symmetric ξ η
      (2 • C.leviRhoCompact) κ (hcross τ σ ξ η hlow.1 hσ hlow.2.1 hη)).mpr
        (hlow.2.2 σ η hσ hη)

end ClassicalFPP.SectionFour
