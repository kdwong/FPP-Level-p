import ClassicalFPP.RealMatrixDetSign
import ClassicalFPP.SectionFourPlaneCompactPlaneEquiv
import ClassicalFPP.ParabolicParameterCharacters

/-!
# The real-line sign on the plane parabolic

The sign of the determinant of the one-dimensional Levi block restricts,
on the determinant-one compact intersection, to the determinant sign of
the orthogonal plane block.
-/

noncomputable section
open Filter Matrix Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The sign of the real line determinant in the original plane parabolic. -/
def planeLineDetSign : planeRealParabolicGroup →* ℂˣ :=
  (detSignCharacter (n := Fin 1)).comp
    ((MonoidHom.fst (GL (Fin 1) ℝ) (GL (Fin 2) ℝ)).comp
      (leviBlocks planeBlockIndices))

theorem planeLineDetSign_apply (g : planeRealParabolicGroup) :
    (planeLineDetSign g : ℂ) =
      (SignType.sign (leviBlocks planeBlockIndices g).1.val.det : ℂ) := by
  exact detSignCharacter_apply _

theorem planeLineDetSign_compact (c : planeOriginalCompactIntersection) :
    (planeLineDetSign (⟨c.val, c.property.1⟩ : planeRealParabolicGroup) : ℂ) =
      (SignType.sign (planeOriginalCompactPlaneProjection c).val.val.det : ℂ) := by
  let cp : planeRealParabolicGroup := ⟨c.val, c.property.1⟩
  let a : ℝ := (leviBlocks planeBlockIndices cp).1.val.det
  let b : ℝ := (leviBlocks planeBlockIndices cp).2.val.det
  have htotal : cp.val.val.det = 1 :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp
      ((mem_planeOriginalCompactSubgroup c.val).mp c.property.2)).2
  have hp : a * b = 1 := by
    simpa [a, b] using (det_eq_mul_leviBlocks planeBlockIndices cp).symm.trans htotal
  have hb0 : b = (planeOriginalCompactPlaneProjection c).val.val.det := by
    rfl
  have hb : b * b = 1 := by
    have h := congrArg Matrix.det
      ((Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp
        ((mem_typeAGeneralLinearOrthogonalSubgroup
          (planeOriginalCompactPlaneProjection c).val).mp
            (planeOriginalCompactPlaneProjection c).property))
    simpa only [hb0, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using h
  have hab : a = b := by
    calc
      a = a * (b * b) := by rw [hb]; simp
      _ = (a * b) * b := by ring
      _ = b := by rw [hp]; simp
  rw [planeLineDetSign_apply]
  change (SignType.sign a : ℂ) = (SignType.sign b : ℂ)
  rw [hab]

theorem planeLineDetSign_continuous : Continuous planeLineDetSign :=
  detSignCharacter_continuous.comp
    ((contMDiff_leviBlocks planeBlockIndices).fst.continuous)

theorem planeLineDetSign_smooth :
    ContMDiff 𝓘(ℝ, planeRealParabolicAlgebra) 𝓘(ℝ, ℂ) ∞ planeLineDetSign :=
  TauCeti.Lie.contMDiff_of_continuous_monoidHom planeLineDetSign planeLineDetSign_continuous

local notation "Iₚ" => 𝓘(ℝ, planeRealParabolicAlgebra)
local notation "P" => planeRealParabolicGroup

/-- The sign character is locally equal to one at the identity. -/
theorem planeLineDetSign_eventually_one :
    planeLineDetSign =ᶠ[𝓝 (1 : P)] (fun _ => (1 : ℂˣ)) := by
  have hd : Continuous (fun g : P => (leviBlocks planeBlockIndices g).1.val.det) :=
    (contDiff_det (𝕜 := ℝ) (n := Fin 1)).continuous.comp
      (Units.continuous_val.comp (contMDiff_leviBlocks planeBlockIndices).fst.continuous)
  have h1 : (leviBlocks planeBlockIndices (1 : P)).1.val.det = 1 := by simp
  have hp : ∀ᶠ g in 𝓝 (1 : P), 0 < (leviBlocks planeBlockIndices g).1.val.det :=
    hd.continuousAt.eventually (eventually_gt_nhds (by simpa [h1]))
  filter_upwards [hp] with g hg
  apply Units.ext
  rw [planeLineDetSign_apply, sign_pos hg]
  simp

/-- The real-line sign contributes no infinitesimal scalar to induction. -/
theorem planeLineDetSign_lieDifferential_zero
    (X : GroupLieAlgebra Iₚ P) :
    scalarCharacterLieDifferential planeLineDetSign planeLineDetSign_smooth X = 0 := by
  change LieGroups.unitsLieAlgebraEquiv (A := ℂ)
    (LieGroups.homLieDifferential (I := Iₚ) (J := 𝓘(ℝ, ℂ)) planeLineDetSign X) = 0
  have hm : LieGroups.homLieDifferential (I := Iₚ) (J := 𝓘(ℝ, ℂ)) planeLineDetSign X = 0 := by
    change (mfderiv Iₚ 𝓘(ℝ, ℂ) planeLineDetSign 1) X = 0
    rw [planeLineDetSign_eventually_one.mfderiv_eq]
    simp
  rw [hm, map_zero]

end ClassicalFPP.SectionFour.RealPlane
