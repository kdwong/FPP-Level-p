import ClassicalFPP.SectionFourNestedRelativeGrading

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

universe u
variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation]

/-- The original fine Levi and its actual inclusion inside the outer Levi. -/
def nestedRelativeLeviEquiv (N : NestedNormalizedParabolicData Q₁ Q₂) :
    Q₁.l ≃ₗ⁅ℂ⁆ (Q₁.l.comap Q₂.l.incl) where
  toFun x := ⟨⟨x.val, N.levi_le x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

theorem nestedRelativeLeviEquiv_inclusion (N : NestedNormalizedParabolicData Q₁ Q₂) :
    (Q₁.l.comap Q₂.l.incl).incl.comp (nestedRelativeLeviEquiv N).toLieHom =
      LieSubalgebra.inclusion N.levi_le := rfl

def nestedRelativeParabolicToFine (N : NestedNormalizedParabolicData Q₁ Q₂) :
    (Q₁.q.comap Q₂.l.incl) →ₗ⁅ℂ⁆ Q₁.q where
  toFun x := ⟨x.val.val, x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

def nestedRelativeLeviProjection (N : NestedNormalizedParabolicData Q₁ Q₂) :
    (Q₁.q.comap Q₂.l.incl) →ₗ⁅ℂ⁆ (Q₁.l.comap Q₂.l.incl) :=
  (nestedRelativeLeviEquiv N).toLieHom.comp
    (Q₁.projection.comp (nestedRelativeParabolicToFine N))

theorem nestedRelative_levi_le_parabolic (N : NestedNormalizedParabolicData Q₁ Q₂) :
    Q₁.l.comap Q₂.l.incl ≤ Q₁.q.comap Q₂.l.incl := fun _ h ↦ Q₁.levi_le_parabolic h

theorem nestedRelative_radical_le_parabolic (N : NestedNormalizedParabolicData Q₁ Q₂) :
    Q₁.u.comap Q₂.l.incl ≤ Q₁.q.comap Q₂.l.incl := fun _ h ↦ Q₁.radical_le_parabolic h

theorem nestedRelativeLeviProjection_levis (N : NestedNormalizedParabolicData Q₁ Q₂)
    (x : Q₁.l.comap Q₂.l.incl) :
    nestedRelativeLeviProjection N
      (LieSubalgebra.inclusion (nestedRelative_levi_le_parabolic N) x) = x := by
  obtain ⟨v, rfl⟩ := (nestedRelativeLeviEquiv N).surjective x
  change nestedRelativeLeviEquiv N
    (Q₁.projection (LieSubalgebra.inclusion Q₁.levi_le_parabolic v)) = nestedRelativeLeviEquiv N v
  exact congrArg (nestedRelativeLeviEquiv N) (Q₁.projection_levis v)

theorem nestedRelativeLeviProjection_radical (N : NestedNormalizedParabolicData Q₁ Q₂)
    (x : Q₁.u.comap Q₂.l.incl) :
    nestedRelativeLeviProjection N
      (LieSubalgebra.inclusion (nestedRelative_radical_le_parabolic N) x) = 0 := by
  change nestedRelativeLeviEquiv N (Q₁.projection ⟨x.val.val, Q₁.radical_le_parabolic x.property⟩) = 0
  have hx : (x.val.val : ℂ ⊗[ℝ] g₀) ∈ Q₁.u := x.property
  have hz := (Q₁.projection_kernel
    (⟨x.val.val, Q₁.radical_le_parabolic hx⟩ : Q₁.q)).mpr hx
  rw [hz, map_zero]

theorem nestedRelative_levi_normalizes_oppositeRadical
    (N : NestedNormalizedParabolicData Q₁ Q₂)
    (x : Q₁.l.comap Q₂.l.incl) (y : Q₁.oppositeRadical.comap Q₂.l.incl) :
    ⁅(x : Q₂.l), (y : Q₂.l)⁆ ∈ Q₁.oppositeRadical.comap Q₂.l.incl :=
  Q₁.lie_mem_oppositeRadical ⟨x.val.val, x.property⟩ ⟨y.val.val, y.property⟩

/-- The actual relative PBW projection, using the original fine Levi
retraction and the proved opposite-radical decomposition of the outer Levi. -/
def nestedRelativePBWProjection (N : NestedNormalizedParabolicData Q₁ Q₂) :
    UniversalEnvelopingAlgebra ℂ Q₂.l →ₗ[ℂ]
      UniversalEnvelopingAlgebra ℂ (Q₁.l.comap Q₂.l.incl) :=
  ParabolicPBW.projection (nestedRelative_isCompl_parabolic_oppositeRadical N)
    (nestedRelativeLeviProjection N)

end ClassicalFPP.SectionFour
