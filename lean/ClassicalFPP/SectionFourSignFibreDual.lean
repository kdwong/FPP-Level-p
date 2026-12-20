import ClassicalFPP.ExteriorVolumeDuality

/-! The exterior basis coordinate in the determinant-twisted dual. -/

noncomputable section

open Module Set.powersetCard

namespace ClassicalFPP

/-- Under exterior volume duality, the complementary basis wedge gives
the prescribed basis coordinate, with the scalar determined by their
top exterior product. -/
theorem exteriorVolumePair_compl_coord {F I V : Type*} [Field F] [Fintype I] [LinearOrder I]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {a k : ℕ}
    (B : Basis I F V) (hm : Module.finrank F V = a + k)
    (S : Set.powersetCard I k) (T : Set.powersetCard I a) (hT : T.val = S.valᶜ)
    (ω : Module.Dual F (⋀[F]^(a + k) V)) (hω : ω ≠ 0) :
    let x := B.exteriorPower a T
    let c := ω (wedgeProduct x (B.exteriorPower k S))
    c ≠ 0 ∧ exteriorVolumePair ω x = c • (B.exteriorPower k).coord S := by
  classical
  intro x c
  let b := B.exteriorPower k
  have he : exteriorVolumePair ω x = c • b.coord S := by
    apply b.ext
    intro U
    by_cases hU : U = S
    · subst U
      simp [c, b, Basis.coord_apply]
    · have hd : ¬ Disjoint T.val U.val := by
        intro h
        apply hU
        apply Subtype.ext
        rw [hT, disjoint_comm] at h
        exact Finset.eq_of_subset_of_card_le (disjoint_compl_right_iff.mp h)
          (S.prop.trans U.prop.symm).le
      have hw : wedgeProduct x (b U) = 0 := by
        apply Subtype.ext
        change (B.exteriorPower a T : ExteriorAlgebra F V) *
          (B.exteriorPower k U : ExteriorAlgebra F V) = 0
        rw [← ExteriorAlgebra.basis_eq_coe_basis, ← ExteriorAlgebra.basis_eq_coe_basis]
        exact ExteriorAlgebra.basis_mul_of_not_disjoint B T U hd
      have hc : b.coord S (b U) = 0 := by simp [Basis.coord_apply, hU]
      rw [exteriorVolumePair_apply, hw, map_zero, LinearMap.smul_apply, hc, smul_zero]
  refine ⟨fun hc ↦ ?_, he⟩
  rw [hc, zero_smul] at he
  apply (B.exteriorPower a).ne_zero T
  let E := exteriorVolumeDuality hm ω hω
  apply E.injective
  change exteriorVolumePair ω x = E 0
  rw [map_zero]
  exact he

end ClassicalFPP
