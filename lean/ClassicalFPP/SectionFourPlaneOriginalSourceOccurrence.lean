import SharedGK.Modules.Basic
import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.SectionFourPlaneOriginalFibreSource
import ClassicalFPP.CoinducedSections

/-! The prescribed source compact type occurs in the actual compact induced representation. -/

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

private local instance occurrenceReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance occurrenceTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "O₂" => planeOriginalPlaneCompact
local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)

private abbrev inclusionK : planeOriginalCompactIntersection →* planeOriginalCompactSubgroup :=
  Subgroup.inclusion (show planeOriginalCompactIntersection ≤ planeOriginalCompactSubgroup
    from inf_le_right)

theorem planeOriginalPlaneCompactInclusion_projection (c : planeOriginalCompactIntersection) :
    planeOriginalPlaneCompactInclusion (planeOriginalCompactPlaneProjection c) =
      planeOriginalCompactEquiv.symm (inclusionK c) := by
  change planeOriginalCompactEquiv.symm
    (inclusionK (planeOriginalCompactPlaneEquiv.symm (planeOriginalCompactPlaneEquiv c))) = _
  rw [planeOriginalCompactPlaneEquiv.symm_apply_apply]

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
/-- Frobenius reciprocity constructs the original source compact
intertwiner. Its identity evaluation sends the prescribed highest vector
to the prescribed nonzero primitive inducing vector. -/
theorem exists_planeOriginalSourceOccurrence :
    letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
    letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
    ∀ (k : ℕ) (hk : 0 < k) (v : U)
      (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ)))
      (vp : D) (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-(k : ℂ))),
    ∃ T : τ.IntertwiningMap (planeOriginalSpecialOrthogonalInduction ρ),
      planeOriginalCompactEvaluation ρ (T v) = vp := by
  letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
  letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
  intro k hk v P vp Pp
  obtain ⟨φ, hφv⟩ := exists_planeOriginalFibreSource ρ h τ hτ k hk v P vp Pp
  let μ : Representation ℂ planeOriginalCompactSubgroup U :=
    τ.comp planeOriginalCompactEquiv.symm.toMonoidHom
  let hμ := hτ.comp planeOriginalCompactEquiv.symm.toMonoidHom planeOriginalCompactEquiv_symm_smooth
  let ρC : Representation ℂ planeOriginalCompactIntersection D :=
    ρ.comp planeOriginalCompactPlaneProjection
  let φC : Representation.IntertwiningMap (μ.comp inclusionK) ρC :=
    φ.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ (by
      intro c u
      change φ (τ (planeOriginalCompactEquiv.symm (inclusionK c)) u) =
        ρ (planeOriginalCompactPlaneProjection c) (φ u)
      rw [← planeOriginalPlaneCompactInclusion_projection]
      exact φ.isIntertwining (τ.comp planeOriginalPlaneCompactInclusion) ρ
        (planeOriginalCompactPlaneProjection c) u)
  let f := (coinducedIntertwiningEquiv inclusionK μ ρC).symm φC
  let TK := (smoothLocallyFinitePartIntertwiningEquiv (I := Iₖ)
    (coind inclusionK ρC) inferInstance hμ).symm f
  let T : τ.IntertwiningMap (planeOriginalSpecialOrthogonalInduction ρ) :=
    TK.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ (by
      intro g u
      have he := TK.isIntertwining μ (planeOriginalCompactInduction ρ).toRepresentation
        (planeOriginalCompactEquiv g) u
      change TK (τ (planeOriginalCompactEquiv.symm (planeOriginalCompactEquiv g)) u) = _ at he
      rw [planeOriginalCompactEquiv.symm_apply_apply] at he
      exact he)
  have hε (u : U) : planeOriginalCompactEvaluation ρ (T u) = φ u := by
    change (f u).val 1 = φ u
    have he := ClassicalFPP.CompactSections.leftSection_lift inclusionK μ ρC φC u 1
    change (f u).val (1 : planeOriginalCompactSubgroup)⁻¹ =
      φC (μ ((1 : planeOriginalCompactSubgroup)⁻¹) u) at he
    rw [inv_one, map_one, Module.End.one_apply] at he
    exact he
  exact ⟨T, (hε v).trans hφv⟩

end ClassicalFPP.SectionFour.RealPlane
