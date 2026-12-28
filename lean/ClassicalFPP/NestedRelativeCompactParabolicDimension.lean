import ClassicalFPP.SectionFourNestedRelativeDegree
import ClassicalFPP.CompactParabolicRadicalProjection

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour.NestedNormalizedParabolicData

universe u

variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation] (N : NestedNormalizedParabolicData Q₁ Q₂)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "J" => (((Q₁.q ⊓ Q₂.l) ⊓ P.k) : LieSubalgebra ℂ 𝔤)
local notation "L" => Q₁.q.comap P.k.incl
local notation "U" => P.k.comap Q₁.u.incl
local notation "S" => (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule) ⊓ P.k.toSubmodule
local notation "H" => Q₁.l.toSubmodule.comap (J).incl.toLinearMap

/-- The compact parabolic of the nested datum modulo its fine compact
Levi tangent has dimension equal to the actual relative induction degree. -/
theorem finrank_relativeCompactParabolicQuotient
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) :
    Module.finrank ℂ (↥(J) ⧸ H) = N.relative.degree := by
  let i : ↥(J) →ₗ[ℂ] L :=
    { toFun := fun x ↦ ⟨⟨x.val, x.property.2⟩, x.property.1.1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let j : U →ₗ[ℂ] 𝔤 := Q₁.u.incl.toLinearMap.comp (U).incl.toLinearMap
  let f := (j.comp (Q₁.compactParabolicRadicalPart.comp i)).codRestrict S (by
    intro x
    let y := Q₁.compactParabolicRadicalPart (i x)
    refine ⟨⟨y.val.property, ?_⟩, y.property⟩
    change (x : 𝔤) - ((Q₁.compactParabolicProjection (i x) : P.k) : 𝔤) ∈ Q₂.l
    exact Q₂.l.sub_mem x.property.1.2 (N.levi_le (Q₁.compactParabolicProjection (i x)).property))
  have hker : LinearMap.ker f = H := by
    ext x
    change f x = 0 ↔ (x : 𝔤) ∈ Q₁.l
    constructor
    · intro hx
      have hx' : (x : 𝔤) - ((Q₁.compactParabolicProjection (i x) : P.k) : 𝔤) = 0 :=
        congrArg Subtype.val hx
      rw [sub_eq_zero.mp hx']
      exact (Q₁.compactParabolicProjection (i x)).property
    · intro hx
      have ht : (i x : P.k) ∈ Q₁.compactLeviTangent hA := by
        change (i x : P.k) ∈ (Q₁.compactLeviTangent hA).toSubmodule
        rw [Q₁.compactLeviTangent_toSubmodule hA]
        exact hx
      apply Subtype.ext
      change j (Q₁.compactParabolicRadicalPart (i x)) = 0
      rw [Q₁.compactParabolicRadicalPart_eq_zero_of_tangent hA (i x) ht, map_zero]
  have hsurj : Function.Surjective f := by
    intro y
    let x : ↥(J) := ⟨y.val, ⟨⟨Q₁.radical_le_parabolic y.property.1.1, y.property.1.2⟩, y.property.2⟩⟩
    let z : U := ⟨⟨y.val, y.property.1.1⟩, y.property.2⟩
    refine ⟨x, Subtype.ext ?_⟩
    change j (Q₁.compactParabolicRadicalPart (Q₁.compactRadicalInParabolic z)) = y.val
    rw [Q₁.compactParabolicRadicalPart_inclusion]
    rfl
  rw [← hker, N.relative_degree_eq_embedded hA]
  exact (f.quotKerEquivOfSurjective hsurj).finrank_eq

end ClassicalFPP.SectionFour.NestedNormalizedParabolicData
