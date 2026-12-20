import ClassicalFPP.SplitSymplecticEndRankOneRotationCompact
import ClassicalFPP.SplitSymplecticEndRankOneParabolicSL2
import ClassicalFPP.SectionThreeSl2Factorization

/-!
# Parabolic--compact factorization in the original rank-one symplectic group

The upper-triangular--rotation factorization of `SL₂(ℝ)` transports through
the explicit rank-one symplectic isomorphism.  Its two factors lie in the
original real-line parabolic and compact symplectic subgroup, respectively.
-/

noncomputable section
open Matrix ClassicalFPP.SplitSymplecticEnd
open Langlands.RealCoveringGroups

set_option autoImplicit false

/-- Every original rank-one real symplectic matrix is a product of an element
of the original real-line parabolic and an element of the original compact
symplectic subgroup. -/
theorem rank_one_real_line_parabolic_compact_factorization
    (g : Matrix.symplecticGroup (Fin 1) ℝ) :
    ∃ p : realLineParabolic 1 0,
      ∃ k : symplecticOrthogonalSubgroup (Fin 1),
        g = (p : Matrix.symplecticGroup (Fin 1) ℝ) * k := by
  let E := real_symplectic_fin_one_SL2_homeomorph
  obtain ⟨b, t, hb⟩ :=
    ClassicalFPP.SectionThree.sl2_upperTriangular_rotation_factorization (E g)
  have hp : E.symm (b : RealCoveringGroup.RealSL 2) ∈ realLineParabolic 1 0 := by
    rw [rank_one_real_line_parabolic_iff_SL2_upper_triangular]
    change (E (E.symm (b : RealCoveringGroup.RealSL 2))).val 1 0 = 0
    rw [E.apply_symm_apply]
    exact b.property
  have hk : E.symm (sl2Rotation t) ∈ symplecticOrthogonalSubgroup (Fin 1) :=
    rank_one_rotation_preimage_mem_compact t
  refine ⟨⟨E.symm b, hp⟩, ⟨E.symm (sl2Rotation t), hk⟩, ?_⟩
  apply E.injective
  simpa [E] using hb
