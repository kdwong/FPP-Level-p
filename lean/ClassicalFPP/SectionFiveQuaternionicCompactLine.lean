import ClassicalFPP.SectionFiveQuaternionicLineHighest
import ClassicalFPP.SectionFiveQuaternionicDiagonalCompact

/-! The original compact quaternionic line group is the norm-one quaternion group. -/

noncomputable section
open scoped Quaternion

namespace ClassicalFPP.SectionFive

local notation "E" => EuclideanSpace ℝ (Fin 1 × Fin 4)

/-- The original real quaternionic coordinate on a single line. -/
def quaternionicCompactLineCoordinates : E ≃ₗᵢ[ℝ] ℍ where
  toLinearEquiv := ((endQuaternionTuple (d := 1)).toLinearEquiv.trans
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℍ))).trans (LinearEquiv.funUnique (Fin 1) ℝ ℍ)
  norm_map' v := by
    let q := endQuaternionTuple v (0 : Fin 1)
    have he : endQuaternionTuple v = WithLp.toLp 2 (fun _ : Fin 1 ↦ q) := by
      apply PiLp.ext
      intro i
      exact congrArg (endQuaternionTuple v) (Subsingleton.elim i 0)
    change ‖q‖ = ‖v‖
    rw [← (endQuaternionTuple (d := 1)).norm_map v, he]
    change ‖q‖ = ‖WithLp.toLp (2 : ENNReal) (Function.const (Fin 1) q)‖
    rw [PiLp.norm_toLp_const']
    simp

theorem quaternionicCompactLineCoordinates_right (q : ℍ) (v : E) :
    quaternionicCompactLineCoordinates (endQuaternionScalarRight q v) =
      quaternionicCompactLineCoordinates v * q :=
  endQuaternionScalarRight_apply q v 0

/-- Left multiplication by a norm-one quaternion on the original
right-quaternionic Hermitian line. -/
def quaternionicCompactLineHom : unitary ℍ →* endQuaternionUnitaryGroup 1 where
  toFun u := ⟨quaternionicCompactLineCoordinates.trans
      ((Unitary.mulLeft ℝ ℍ u).trans quaternionicCompactLineCoordinates.symm), by
    intro q v
    apply quaternionicCompactLineCoordinates.injective
    change (u : ℍ) * quaternionicCompactLineCoordinates
      (endQuaternionScalarRight q v) =
      quaternionicCompactLineCoordinates (endQuaternionScalarRight q
        (quaternionicCompactLineCoordinates.symm
          ((u : ℍ) * quaternionicCompactLineCoordinates v)))
    rw [quaternionicCompactLineCoordinates_right, quaternionicCompactLineCoordinates_right,
      quaternionicCompactLineCoordinates.apply_symm_apply]
    exact (mul_assoc _ _ _).symm⟩
  map_one' := by
    apply Subtype.ext
    apply LinearIsometryEquiv.ext
    intro v
    apply quaternionicCompactLineCoordinates.injective
    change (1 : ℍ) * quaternionicCompactLineCoordinates v =
      quaternionicCompactLineCoordinates v
    exact one_mul _
  map_mul' u w := by
    apply Subtype.ext
    apply LinearIsometryEquiv.ext
    intro v
    apply quaternionicCompactLineCoordinates.injective
    change quaternionicCompactLineCoordinates (quaternionicCompactLineCoordinates.symm
      (((u : ℍ) * (w : ℍ)) * quaternionicCompactLineCoordinates v)) =
      quaternionicCompactLineCoordinates (quaternionicCompactLineCoordinates.symm
        ((u : ℍ) * quaternionicCompactLineCoordinates
          (quaternionicCompactLineCoordinates.symm
            ((w : ℍ) * quaternionicCompactLineCoordinates v))))
    simp only [quaternionicCompactLineCoordinates.apply_symm_apply]
    exact mul_assoc _ _ _

theorem quaternionicCompactLineHom_action (u : unitary ℍ) (v : E) :
    quaternionicCompactLineCoordinates ((quaternionicCompactLineHom u).val v) =
      (u : ℍ) * quaternionicCompactLineCoordinates v :=
  quaternionicCompactLineCoordinates.apply_symm_apply _

theorem quaternionicCompactLineHom_bijective : Function.Bijective quaternionicCompactLineHom := by
  constructor
  · intro u w huw
    apply Subtype.ext
    have he := congrArg (fun A : endQuaternionUnitaryGroup 1 ↦
      quaternionicCompactLineCoordinates
        (A.val (quaternionicCompactLineCoordinates.symm 1))) huw
    simpa only [quaternionicCompactLineHom_action,
      quaternionicCompactLineCoordinates.apply_symm_apply, mul_one] using he
  · intro A
    let a := quaternionicCompactLineCoordinates
      (A.val (quaternionicCompactLineCoordinates.symm 1))
    have hn : ‖a‖ = 1 := by
      dsimp only [a]
      rw [quaternionicCompactLineCoordinates.norm_map, A.val.norm_map,
        quaternionicCompactLineCoordinates.symm.norm_map, norm_one]
    have hs : Quaternion.normSq a = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, hn, one_mul]
    let u : unitary ℍ := ⟨a, by
      rw [Unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star, hs]
      exact ⟨rfl, rfl⟩⟩
    refine ⟨u, ?_⟩
    apply Subtype.ext
    apply LinearIsometryEquiv.ext
    intro v
    apply quaternionicCompactLineCoordinates.injective
    rw [quaternionicCompactLineHom_action]
    have hv : endQuaternionScalarRight (quaternionicCompactLineCoordinates v)
        (quaternionicCompactLineCoordinates.symm 1) = v := by
      apply quaternionicCompactLineCoordinates.injective
      rw [quaternionicCompactLineCoordinates_right,
        quaternionicCompactLineCoordinates.apply_symm_apply, one_mul]
    have he := congrArg quaternionicCompactLineCoordinates
      (A.property (quaternionicCompactLineCoordinates v)
        (quaternionicCompactLineCoordinates.symm 1))
    rw [hv, quaternionicCompactLineCoordinates_right] at he
    exact he.symm

/-- The specified group equivalence `Sp(1) ≃ {q∈H : |q|=1}`,
with the direction from quaternionic units to the original isometry group. -/
def quaternionicCompactLineEquiv : unitary ℍ ≃* endQuaternionUnitaryGroup 1 :=
  MulEquiv.ofBijective quaternionicCompactLineHom quaternionicCompactLineHom_bijective

/-- The original compact line group maps into the actual quaternionic
multiplicative group used by the inducing coefficient. -/
def quaternionicCompactLineUnits : endQuaternionUnitaryGroup 1 →* ℍˣ :=
  Unitary.toUnits.comp quaternionicCompactLineEquiv.symm.toMonoidHom

theorem quaternionicCompactLineUnits_norm (u : endQuaternionUnitaryGroup 1) :
    ‖(quaternionicCompactLineUnits u : ℍ)‖ = 1 :=
  CStarRing.norm_coe_unitary (quaternionicCompactLineEquiv.symm u)

end ClassicalFPP.SectionFive
