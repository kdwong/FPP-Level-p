import ClassicalFPP.SplitSymplecticEndRealLineCharacter

/-! Restriction of the real parabolic line character to the compact
intersection. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups ClassicalFPP.SplitSymplecticEnd
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SplitSymplecticEnd

variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "r" => Fintype.card (Unit ⊕ J)
local notation "i₀" => ((Fintype.equivFin (Unit ⊕ J)) (Sum.inl ()))

/-- Inclusion of the compact line stabilizer into the real symplectic
line parabolic. -/
def compactParabolicInclusion : endCompactIntersectionProduct J →*
    realLineParabolic r i₀ where
  toFun c := ⟨(endActualCompactIntersectionInclusion c).val, by
    have h := (Set.ext_iff.mp actual_compact_parabolic_intersection
      (endActualCompactIntersectionInclusion c)).mp ⟨c, rfl⟩
    exact h⟩
  map_one' := by
    apply Subtype.ext
    exact congrArg (fun k : symplecticOrthogonalSubgroup (Fin r) ↦ k.val)
      (map_one (endActualCompactIntersectionInclusion (J := J)))
  map_mul' c d := by
    apply Subtype.ext
    exact congrArg (fun k : symplecticOrthogonalSubgroup (Fin r) ↦ k.val)
      (map_mul (endActualCompactIntersectionInclusion (J := J)) c d)

theorem lineScalar_on_compact (c : endCompactIntersectionProduct J) :
    realLineScalar r i₀ (compactParabolicInclusion c) = c.1.val := by
  have hreal := endCompactIntersection_real_active_line c
  have hnative := (native_real_active_line_iff
    (endCompactIntersectionInclusion c) c.1.val).mpr hreal
  have hact := realLineScalar_action r i₀ (compactParabolicInclusion c)
  have he := congrFun (hact.symm.trans hnative) (Sum.inl i₀)
  simpa [Pi.single_apply, Pi.smul_apply, smul_eq_mul] using he

/-- On the compact intersection, the real parabolic line character is the
sign of the active real coordinate. -/
theorem realLineCharacter_compact :
    (realLineCharacter r i₀).comp (compactParabolicInclusion (J := J)) =
      (Unitary.toUnits : unitary ℝ →* ℝˣ).comp
        (MonoidHom.fst (unitary ℝ) (Matrix.unitaryGroup J ℂ)) := by
  ext c
  exact lineScalar_on_compact c

end ClassicalFPP.SplitSymplecticEnd
