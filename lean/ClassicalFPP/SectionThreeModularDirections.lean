import SharedGK.Modules.Basic
import ClassicalFPP.SectionThreeModularNormalization

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

open Langlands.RealCoveringGroups
open Module
open scoped ContDiff Manifold

namespace ClassicalFPP.NormalizedParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

/-- The linear span of the brackets in a real Lie subalgebra, regarded
as a subspace of the ambient Lie algebra. -/
def bracketSpan {g : Type*} [LieRing g] [LieAlgebra ℝ g] (m : LieSubalgebra ℝ g) :
    Submodule ℝ g :=
  Submodule.span ℝ (Set.range fun xy : m × m ↦ ⁅(xy.1 : g), (xy.2 : g)⁆)

/-- A complex-valued real Lie algebra character vanishes on every bracket. -/
theorem lieCharacter_bracket_eq_zero
    {g : Type*} [LieRing g] [LieAlgebra ℝ g] (d : g →ₗ⁅ℝ⁆ ℂ) (X Y : g) :
    d ⁅X, Y⁆ = 0 := by
  rw [d.map_lie, Ring.lie_def, mul_comm (d X), sub_self]

/-- A character vanishes on the derived linear span of any subalgebra. -/
theorem lieCharacter_eq_zero_on_bracketSpan
    {g : Type*} [LieRing g] [LieAlgebra ℝ g] (d : g →ₗ⁅ℝ⁆ ℂ)
    (m : LieSubalgebra ℝ g) : bracketSpan m ≤ d.toLinearMap.ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨X, Y⟩, rfl⟩
  exact lieCharacter_bracket_eq_zero d X Y

/-- A nonzero grading on a basis of a nilradical forces every character
to vanish on its image. This uses the actual ambient brackets. -/
theorem lieCharacter_eq_zero_on_weight_basis_image
    {g n ι : Type*} [LieRing g] [LieAlgebra ℝ g]
    [AddCommGroup n] [Module ℝ n]
    (d : g →ₗ⁅ℝ⁆ ℂ) (D : n →ₗ[ℝ] g) (b : Basis ι ℝ n)
    (H : g) (weight : ι → ℝ) (hne : ∀ i, weight i ≠ 0)
    (hweight : ∀ i, ⁅H, D (b i)⁆ = weight i • D (b i)) :
    ∀ v, d (D v) = 0 := by
  have hz : d.toLinearMap.comp D = 0 := by
    apply b.ext
    intro i
    change d (D (b i)) = 0
    have h := lieCharacter_bracket_eq_zero d H (D (b i))
    rw [hweight, map_smul] at h
    exact (smul_eq_zero.mp h).resolve_left (hne i)
  intro v
  exact LinearMap.congr_fun hz v

variable {P EP HP : Type*} [Group P] [TopologicalSpace P]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  [ChartedSpace HP P] [LieGroup IP ∞ P]
  [IsTopologicalGroup P] [LocallyCompactSpace P] [T2Space P]
  [SecondCountableTopology P] [FiniteDimensional ℝ EP]

/-- The actual half-modular differential vanishes on compact tangent images. -/
theorem halfModularCharacter_differential_compact_eq_zero
    {C EC HC : Type*} [Group C] [TopologicalSpace C] [CompactSpace C]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
    {IC : ModelWithCorners ℝ EC HC} [ChartedSpace HC C]
    (j : C →* P) (hj : ContMDiff IC IP ∞ j) (Z : GroupLieAlgebra IC C) :
    scalarCharacterLieDifferential (halfModularCharacter : P →* ℂˣ)
      (contMDiff_halfModularCharacter (I := IP))
        (LieGroups.homLieDifferential (I := IC) (J := IP) j Z) = 0 := by
  apply scalarCharacterLieDifferential_eq_zero_of_comp_eq_one
    (halfModularCharacter : P →* ℂˣ) (contMDiff_halfModularCharacter (I := IP)) j hj
  exact MonoidHom.ext fun c ↦ halfModularCharacter_eq_one_of_compact j hj.continuous c

/-- For a Levi direction lying in the sum of a compact tangent image and
the derived algebra, the actual half-modular differential is zero. -/
theorem halfModularCharacter_differential_Levi_eq_zero
    {C EC HC : Type*} [Group C] [TopologicalSpace C] [CompactSpace C]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
    {IC : ModelWithCorners ℝ EC HC} [ChartedSpace HC C]
    (j : C →* P) (hj : ContMDiff IC IP ∞ j)
    (m : LieSubalgebra ℝ (GroupLieAlgebra IP P))
    (hLevi : m.toSubmodule ≤
      (LieGroups.homLieDifferential (I := IC) (J := IP) j).toLinearMap.range ⊔ bracketSpan m)
    (Y : m) :
    scalarCharacterLieDifferential (halfModularCharacter : P →* ℂˣ)
      (contMDiff_halfModularCharacter (I := IP)) Y = 0 := by
  let d := scalarCharacterLieDifferential (halfModularCharacter : P →* ℂˣ)
    (contMDiff_halfModularCharacter (I := IP))
  have hc : (LieGroups.homLieDifferential (I := IC) (J := IP) j).toLinearMap.range ≤
      d.toLinearMap.ker := by
    rintro _ ⟨Z, rfl⟩
    exact halfModularCharacter_differential_compact_eq_zero j hj Z
  exact (sup_le hc (lieCharacter_eq_zero_on_bracketSpan d m)) (hLevi Y.property)

end ClassicalFPP.NormalizedParabolic
