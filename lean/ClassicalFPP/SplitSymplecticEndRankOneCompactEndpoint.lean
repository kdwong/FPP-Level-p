import ClassicalFPP.SplitSymplecticEndRankOneCompactIntersection

/-!
# The half-turn in the original rank-one compact intersection
-/

noncomputable section
open Matrix Langlands.RealCoveringGroups ClassicalFPP.SplitSymplecticEnd
open scoped Matrix Manifold ContDiff
set_option autoImplicit false

/-- The compact rotation through angle `π` belongs to the original
rank-one real-line parabolic. -/
theorem rankOneSymplecticRotation_pi_mem_parabolic :
    (rankOneSymplecticRotation Real.pi :
      Matrix.symplecticGroup (Fin 1) ℝ) ∈ realLineParabolic 1 0 := by
  rw [rank_one_real_line_parabolic_iff_SL2_upper_triangular]
  change (sl2Rotation Real.pi).val 1 0 = 0
  simp [sl2Rotation]

/-- The half-turn belongs to the compact--parabolic intersection. -/
theorem rankOneSymplecticRotation_pi_mem_intersection :
    rankOneSymplecticRotation Real.pi ∈
      (realLineParabolic 1 0).comap
        (symplecticOrthogonalSubgroup (Fin 1)).subtype :=
  rankOneSymplecticRotation_pi_mem_parabolic

/-- The half-turn is distinct from the identity. -/
theorem rankOneSymplecticRotation_pi_ne_one :
    rankOneSymplecticRotation Real.pi ≠
      (1 : symplecticOrthogonalSubgroup (Fin 1)) := by
  intro h
  have h' := congrArg (fun u : symplecticOrthogonalSubgroup (Fin 1) ↦
    real_symplectic_fin_one_SL2_homeomorph
      (u : Matrix.symplecticGroup (Fin 1) ℝ)) h
  have h00 := congrArg (fun g : RealCoveringGroup.RealSL 2 ↦ g.val 0 0) h'
  simp only [rankOneSymplecticRotation,
    real_symplectic_fin_one_SL2_homeomorph.apply_symm_apply] at h00
  norm_num [sl2Rotation] at h00

/-- The original compact--parabolic intersection consists of the identity
and the half-turn. -/
theorem rankOne_compact_intersection_eq_endpoints
    (c : (realLineParabolic 1 0).comap
      (symplecticOrthogonalSubgroup (Fin 1)).subtype) :
    (c : symplecticOrthogonalSubgroup (Fin 1)) = 1 ∨
      (c : symplecticOrthogonalSubgroup (Fin 1)) =
        rankOneSymplecticRotation Real.pi := by
  let p : realLineParabolic 1 0 :=
    (symplecticOrthogonalSubgroup (Fin 1)).subtype.subgroupComap
      (realLineParabolic 1 0) c
  let A := (real_symplectic_fin_one_SL2_homeomorph p.val).val
  have hcA : (real_symplectic_fin_one_SL2_homeomorph
      ((c : symplecticOrthogonalSubgroup (Fin 1)) :
        Matrix.symplecticGroup (Fin 1) ℝ)).val = A := rfl
  have hp : A 1 0 = 0 :=
    (rank_one_real_line_parabolic_iff_SL2_upper_triangular p.val).mp p.property
  have hK : p.val ∈ symplecticOrthogonalSubgroup (Fin 1) := c.val.property
  have ho : A ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
    (rank_one_symplectic_compact_iff_SL2_orthogonal p.val).mp hK
  have horth := (Matrix.mem_orthogonalGroup_iff (A := A)).mp ho
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) horth
  have hs : (A 0 0) ^ 2 = 1 := by
    simpa only [rank_one_realLineScalar_eq_SL2_upper_left] using
      rankOne_compact_intersection_lineScalar_sq_one c
  have hb : A 0 1 = 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] at h00
    nlinarith
  have hd := (real_symplectic_fin_one_SL2_homeomorph p.val).property
  rw [Matrix.det_fin_two] at hd
  have hdiag : A 1 1 = A 0 0 := by
    have ha : A 0 0 ≠ 0 := by nlinarith [hs]
    apply mul_left_cancel₀ ha
    nlinarith [hs, hd]
  have hor : A 0 0 = 1 ∨ A 0 0 = -1 := by
    have hfactor : (A 0 0 - 1) * (A 0 0 + 1) = 0 := by nlinarith [hs]
    rcases mul_eq_zero.mp hfactor with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hor with ha | ha
  · left
    apply Subtype.ext
    apply real_symplectic_fin_one_SL2_homeomorph.injective
    apply Subtype.ext
    ext i j
    rw [hcA]
    fin_cases i <;> fin_cases j <;>
      simp [hp, hb, hdiag, ha]
  · right
    apply Subtype.ext
    apply real_symplectic_fin_one_SL2_homeomorph.injective
    apply Subtype.ext
    ext i j
    rw [hcA]
    simp only [rankOneSymplecticRotation,
      real_symplectic_fin_one_SL2_homeomorph.apply_symm_apply]
    fin_cases i <;> fin_cases j <;>
      simp [hp, hb, hdiag, ha, sl2Rotation]

/-- Membership in the original compact--parabolic intersection is
equivalent to being the identity or the half-turn. -/
theorem rankOne_compact_intersection_iff_endpoints
    (u : symplecticOrthogonalSubgroup (Fin 1)) :
    u ∈ (realLineParabolic 1 0).comap
      (symplecticOrthogonalSubgroup (Fin 1)).subtype ↔
      u = 1 ∨ u = rankOneSymplecticRotation Real.pi := by
  constructor
  · intro hu
    exact rankOne_compact_intersection_eq_endpoints ⟨u, hu⟩
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact rankOneSymplecticRotation_pi_mem_intersection

/-- Every member of the original compact--parabolic intersection commutes
with every member of the rank-one rotation subgroup. -/
theorem rankOne_compact_intersection_commutes_rotation
    (c : (realLineParabolic 1 0).comap
      (symplecticOrthogonalSubgroup (Fin 1)).subtype) (t : ℝ) :
    rankOneSymplecticRotation t * (c : symplecticOrthogonalSubgroup (Fin 1)) =
      (c : symplecticOrthogonalSubgroup (Fin 1)) * rankOneSymplecticRotation t := by
  rcases rankOne_compact_intersection_eq_endpoints c with hc | hc
  · simp [hc]
  · rw [hc]
    calc
      rankOneSymplecticRotation t * rankOneSymplecticRotation Real.pi =
          rankOneSymplecticRotation (t + Real.pi) :=
        (rankOneSymplecticRotation_add t Real.pi).symm
      _ = rankOneSymplecticRotation (Real.pi + t) := by rw [add_comm]
      _ = rankOneSymplecticRotation Real.pi * rankOneSymplecticRotation t :=
        rankOneSymplecticRotation_add Real.pi t

/-- The original compact--parabolic intersection is finite. -/
instance rankOne_compact_intersection_finite :
    Finite ((realLineParabolic 1 0).comap
      (symplecticOrthogonalSubgroup (Fin 1)).subtype) := by
  let C := (realLineParabolic 1 0).comap
    (symplecticOrthogonalSubgroup (Fin 1)).subtype
  have hf : (Set.range (fun c : C ↦ (c : symplecticOrthogonalSubgroup (Fin 1)))).Finite := by
    apply (Set.toFinite ({(1 : symplecticOrthogonalSubgroup (Fin 1)),
      rankOneSymplecticRotation Real.pi} : Set (symplecticOrthogonalSubgroup (Fin 1)))).subset
    rintro u ⟨c, rfl⟩
    rcases rankOne_compact_intersection_eq_endpoints c with h | h <;> simp [h]
  letI := hf.to_subtype
  exact Finite.of_injective_finite_range Subtype.val_injective
