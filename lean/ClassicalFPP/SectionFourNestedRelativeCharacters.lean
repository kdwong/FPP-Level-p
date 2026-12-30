import ClassicalFPP.SectionFourNestedRelativeCoinductionCharacter
import ClassicalFPP.SectionFourPositiveCharacters

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] ProperThetaStableParabolic.leviCartan_isCartan

universe u
variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation]

theorem nestedRelative_cartan_le_parabolic (N : NestedNormalizedParabolicData Q₁ Q₂) :
    Q₂.leviCartan ≤ Q₁.q.comap Q₂.l.incl := by
  intro x hx
  apply Q₁.levi_le_parabolic
  apply Q₁.cartan_le_levi
  change (x : ℂ ⊗[ℝ] g₀) ∈ Q₁.C.h
  rw [N.commonCartan]
  exact hx

/-- Every character of the actual relative parabolic vanishes on its
nilradical; no separate vanishing assumption is required. -/
theorem nestedRelative_lieCharacter_radical
    (N : NestedNormalizedParabolicData Q₁ Q₂)
    (ψ : (Q₁.q.comap Q₂.l.incl) →ₗ⁅ℂ⁆ ℂ)
    (x : Q₁.q.comap Q₂.l.incl) (hx : (x : Q₂.l) ∈ Q₁.u.comap Q₂.l.incl) : ψ x = 0 := by
  apply lieCharacter_positiveIntersection_eq_zero Q₂.leviCartan
    (Q₁.q.comap Q₂.l.incl) (nestedRelativeGrading N) ψ
    (nestedRelative_cartan_le_parabolic N) x
  rwa [nestedRelative_positiveRootSubalgebra N]

/-- A relative parabolic character is the inflation of its restriction
to the genuine fine-Levi section. -/
theorem nestedRelative_lieCharacter_factors
    (N : NestedNormalizedParabolicData Q₁ Q₂)
    (ψ : (Q₁.q.comap Q₂.l.incl) →ₗ⁅ℂ⁆ ℂ) (x : Q₁.q.comap Q₂.l.incl) :
    ψ x = ψ (nestedRelativeFineSection N (nestedRelativeFineProjection N x)) := by
  let y := x - nestedRelativeFineSection N (nestedRelativeFineProjection N x)
  have hy : nestedRelativeFineProjection N y = 0 := by
    dsimp only [y]
    rw [map_sub, nestedRelativeFineProjection_section, sub_self]
  have hu : (y : Q₂.l) ∈ Q₁.u.comap Q₂.l.incl := by
    exact (Q₁.projection_kernel (nestedRelativeParabolicToFine N y)).mp hy
  have hz := nestedRelative_lieCharacter_radical N ψ y hu
  change ψ (x - nestedRelativeFineSection N (nestedRelativeFineProjection N x)) = 0 at hz
  exact sub_eq_zero.mp ((map_sub ψ _ _).symm.trans hz)

theorem nestedRelative_characterTwist_inflation
    (N : NestedNormalizedParabolicData Q₁ Q₂)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Q₁.l →ₗ⁅ℂ⁆ Module.End ℂ V)
    (ψ : (Q₁.q.comap Q₂.l.incl) →ₗ⁅ℂ⁆ ℂ) :
    characterTwistAt V (σ.comp (nestedRelativeFineProjection N)) ψ 1 =
      (characterTwistAt V σ (ψ.comp (nestedRelativeFineSection N)) 1).comp
        (nestedRelativeFineProjection N) := by
  apply LieHom.ext
  intro x
  apply LinearMap.ext
  intro v
  simp only [characterTwistAt_apply, LieHom.comp_apply, one_mul]
  rw [nestedRelative_lieCharacter_factors N ψ x]

end ClassicalFPP.SectionFour
