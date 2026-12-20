import ClassicalFPP.SplitSymplecticEndRankOneFactorization

/-!
# Rotation factorization of the original rank-one symplectic group

The compact factor in the rank-one parabolic--compact decomposition can be
chosen from the explicit rotation curve. This gives the precise covering
assertion required by the rank-one differentiated principal-series formula.
-/

noncomputable section
open Matrix ClassicalFPP.SplitSymplecticEnd
open Langlands.RealCoveringGroups

set_option autoImplicit false

/-- The original rank-one symplectic rotation, as an element of the original
compact subgroup. -/
def rankOneSymplecticRotation (t : ℝ) :
    symplecticOrthogonalSubgroup (Fin 1) :=
  ⟨real_symplectic_fin_one_SL2_homeomorph.symm (sl2Rotation t),
    rank_one_rotation_preimage_mem_compact t⟩

@[simp] theorem rankOneSymplecticRotation_zero :
    rankOneSymplecticRotation 0 = 1 := by
  apply Subtype.ext
  apply real_symplectic_fin_one_SL2_homeomorph.injective
  simp [rankOneSymplecticRotation]

theorem rankOneSymplecticRotation_add (s t : ℝ) :
    rankOneSymplecticRotation (s + t) =
      rankOneSymplecticRotation s * rankOneSymplecticRotation t := by
  apply Subtype.ext
  apply real_symplectic_fin_one_SL2_homeomorph.injective
  simp [rankOneSymplecticRotation, sl2Rotation_add]

/-- The original rank-one symplectic rotation curve is continuous in the
matrix-group topology. -/
theorem continuous_rankOneSymplecticRotation :
    Continuous rankOneSymplecticRotation := by
  apply continuous_induced_rng.mpr
  exact real_symplectic_fin_one_SL2_homeomorph.symm.continuous.comp
    continuous_sl2Rotation

/-- Every original rank-one symplectic element is a product of a member of
the original real-line parabolic and an explicit standard rotation. -/
theorem rank_one_real_line_parabolic_rotation_factorization
    (g : Matrix.symplecticGroup (Fin 1) ℝ) :
    ∃ p : realLineParabolic 1 0,
      ∃ t : ℝ,
        g = (p : Matrix.symplecticGroup (Fin 1) ℝ) *
          (rankOneSymplecticRotation t : Matrix.symplecticGroup (Fin 1) ℝ) := by
  let E := real_symplectic_fin_one_SL2_homeomorph
  obtain ⟨b, t, hb⟩ :=
    ClassicalFPP.SectionThree.sl2_upperTriangular_rotation_factorization (E g)
  have hp : E.symm (b : RealCoveringGroup.RealSL 2) ∈ realLineParabolic 1 0 := by
    rw [rank_one_real_line_parabolic_iff_SL2_upper_triangular]
    change (E (E.symm (b : RealCoveringGroup.RealSL 2))).val 1 0 = 0
    rw [E.apply_symm_apply]
    exact b.property
  refine ⟨⟨E.symm b, hp⟩, t, ?_⟩
  apply E.injective
  simpa [E, rankOneSymplecticRotation] using hb
