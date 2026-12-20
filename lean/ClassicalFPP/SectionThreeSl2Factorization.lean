import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2IwasawaCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2BruhatCell

noncomputable section

open Langlands.RealCoveringGroups

namespace ClassicalFPP.SectionThree

/-- The positive diagonal factors belong to the actual upper triangular subgroup. -/
theorem sl2Diagonal_mem_upperTriangular (s : ℝ) :
    sl2Diagonal s ∈ sl2UpperTriangular := by
  change sl2Diagonal s 1 0 = 0
  simp [sl2Diagonal, Matrix.SpecialLinearGroup.diag2_coe']

/-- The upper unipotent factors belong to the same subgroup. -/
theorem sl2Unipotent_mem_upperTriangular (s : ℝ) :
    sl2Unipotent s ∈ sl2UpperTriangular := by
  change sl2Unipotent s 1 0 = 0
  simp [sl2Unipotent, Matrix.SpecialLinearGroup.transvection_coe, Matrix.single]

/-- The original rotation curve parametrizes the compact factor in the
parabolic-compact decomposition of the actual real special linear group. -/
theorem sl2_upperTriangular_rotation_factorization (g : RealCoveringGroup.RealSL 2) :
    ∃ b : sl2UpperTriangular, ∃ t : ℝ, g = (b : RealCoveringGroup.RealSL 2) * sl2Rotation t := by
  obtain ⟨t, ht⟩ := Circle.exp_surjective (sl2IwasawaAngle g⁻¹)
  have hdec := sl2_iwasawa_decomposition g⁻¹
  rw [← ht, sl2CircleRotation_exp] at hdec
  have hrot : (sl2Rotation t)⁻¹ = sl2Rotation (-t) := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← sl2Rotation_add, neg_add_cancel, sl2Rotation_zero]
  let a := sl2Diagonal (sl2IwasawaLogRadius g⁻¹)
  let n := sl2Unipotent (sl2IwasawaUnipotentParameter g⁻¹)
  have hg : g = n⁻¹ * a⁻¹ * (sl2Rotation t)⁻¹ := by
    have h := congrArg Inv.inv hdec
    simpa only [inv_inv, mul_inv_rev, mul_assoc] using h
  refine ⟨⟨n⁻¹ * a⁻¹, sl2UpperTriangular.mul_mem
    (sl2UpperTriangular.inv_mem (sl2Unipotent_mem_upperTriangular _))
    (sl2UpperTriangular.inv_mem (sl2Diagonal_mem_upperTriangular _))⟩, -t, ?_⟩
  change g = n⁻¹ * a⁻¹ * sl2Rotation (-t)
  rw [← hrot]
  exact hg

/-- The same factorization with the rotation viewed in its given compact subgroup. -/
theorem sl2_factorization_for_rotation_subgroup
    (K : Subgroup (RealCoveringGroup.RealSL 2)) (r : ℝ → K)
    (hr : ∀ t, (r t : RealCoveringGroup.RealSL 2) = sl2Rotation t)
    (g : RealCoveringGroup.RealSL 2) :
    ∃ b : sl2UpperTriangular, ∃ t : ℝ, g = (b : RealCoveringGroup.RealSL 2) * (r t) := by
  obtain ⟨b, t, h⟩ := sl2_upperTriangular_rotation_factorization g
  exact ⟨b, t, by simpa only [hr] using h⟩

/-- Transport of the actual rank-one factorization by a surjective root
homomorphism, when its upper triangular subgroup lies in the given parabolic. -/
theorem parabolic_rotation_factorization_of_sl2_surjective
    {G : Type*} [Group G] (B K : Subgroup G)
    (Φ : RealCoveringGroup.RealSL 2 →* G) (hΦ : Function.Surjective Φ)
    (hB : ∀ b : sl2UpperTriangular, Φ (b : RealCoveringGroup.RealSL 2) ∈ B)
    (r : ℝ → K) (hr : ∀ t, (r t : G) = Φ (sl2Rotation t)) (g : G) :
    ∃ b : B, ∃ t : ℝ, g = (b : G) * (r t : G) := by
  obtain ⟨x, rfl⟩ := hΦ g
  obtain ⟨b, t, hx⟩ := sl2_upperTriangular_rotation_factorization x
  refine ⟨⟨Φ (b : RealCoveringGroup.RealSL 2), hB b⟩, t, ?_⟩
  change Φ x = Φ (b : RealCoveringGroup.RealSL 2) * (r t : G)
  rw [hx, map_mul, hr]

end ClassicalFPP.SectionThree
