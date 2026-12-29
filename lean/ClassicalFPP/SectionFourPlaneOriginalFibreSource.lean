import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.SectionFourPlaneOriginalSourceCartan
import ClassicalFPP.SectionFourPlaneCircleIntegration
import ClassicalFPP.SectionFourPlaneSourceMap

/-! Construction of the prescribed original orthogonal-plane fibre intertwiner. -/

noncomputable section
open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance fibreSourceReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance fibreSourceTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "O₂" => planeOriginalPlaneCompact
local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)

variable {U D : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
  [AddCommGroup D] [Module ℂ D] [LieRingModule planeLie D] [LieModule ℂ planeLie D]
  (ρ : Representation ℂ O₂ D)
  (h : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ) (O₂).subtype ρ
    ((planeUntwistedAction (D := D)).comp
      (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
  (τ : Representation ℂ planeCompactGroup U)
  (hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ)
  [Representation.IsIrreducible τ]

include h in
/-- The primitive weight-k inducing vector occurs in the restriction of
the original highest-weight-k compact representation. The fibre intertwiner
is constructed and sends the prescribed highest vector to that inducing vector. -/
theorem exists_planeOriginalFibreSource :
    letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
    letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
    ∀ (k : ℕ) (hk : 0 < k) (v : U)
      (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ)))
      (vp : D) (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-(k : ℂ))),
    ∃ φ : Representation.IntertwiningMap (τ.comp planeOriginalPlaneCompactInclusion) ρ, φ v = vp := by
  letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
  letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
  letI : LieModule.IsIrreducible ℂ compactLie U := planeCompactDifferential_irreducible τ hτ
  intro k hk v P vp Pp
  let μ : Representation ℂ O₂ U := τ.comp planeOriginalPlaneCompactInclusion
  let hμ := hτ.comp planeOriginalPlaneCompactInclusion planeOriginalPlaneCompactInclusion_smooth
  let RU := planeGroupActionEquiv μ planeOriginalPlaneReflection
  let RD := planeGroupActionEquiv ρ planeOriginalPlaneReflection
  have hH (u : U) : ⁅cartanH, u⁆ = (-2 * Complex.I) •
      finiteRepresentationDifferential inferInstance μ hμ planeOriginalCircleTangent u :=
    planeOriginalSource_cartan τ hτ u
  have hRU : ∀ u, RU ⁅cartanH, u⁆ = -⁅cartanH, RU u⁆ :=
    plane_group_reflection_reverses_cartan μ hμ planeOriginalCircleTangent hH
      planeOriginalPlaneReflection planeOriginalPlaneReflection_adjoint
  have hRD : ∀ d, RD ⁅planeH, d⁆ = -⁅planeH, RD d⁆ :=
    planeOriginalInducing_reflection_cartan ρ h
  have hRU₂ (u : U) : RU (RU u) = u := by
    change μ planeOriginalPlaneReflection (μ planeOriginalPlaneReflection u) = u
    rw [← Module.End.mul_apply, ← map_mul, planeOriginalPlaneReflection_square, map_one]
    rfl
  have hRD₂ (d : D) : RD (RD d) = d := by
    change ρ planeOriginalPlaneReflection (ρ planeOriginalPlaneReflection d) = d
    rw [← Module.End.mul_apply, ← map_mul, planeOriginalPlaneReflection_square, map_one]
    rfl
  obtain ⟨φ, hφ, hR, hv⟩ := exists_planeExtremalSourceMap RU RD hRU hRD hRU₂ hRD₂ k hk v P vp Pp
  refine ⟨φ.intertwiningMap_of_isIntertwiningMap _ _ ?_, hv⟩
  apply planeOriginalCircleReflection_intertwines μ ρ hμ h.isSmoothLocallyFinite φ
  · intro u
    have hc := hφ u
    change φ ⁅cartanH, u⁆ = (2 : ℂ) • ⁅planeH, φ u⁆ at hc
    rw [hH, map_smul, planeOriginalInducing_cartan ρ h] at hc
    apply smul_right_injective D (show (-2 * Complex.I : ℂ) ≠ 0 by norm_num)
    calc
      (-2 * Complex.I) • φ (finiteRepresentationDifferential inferInstance μ hμ
          planeOriginalCircleTangent u) =
        (2 : ℂ) • (-Complex.I • smoothLocallyFiniteDifferential
          h.isSmoothLocallyFinite planeOriginalCircleTangent (φ u)) := hc
      _ = _ := by rw [smul_smul]; congr 1; ring
  · exact hR

end ClassicalFPP.SectionFour.RealPlane
