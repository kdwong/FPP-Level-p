import ClassicalFPP.SplitSymplecticEndRealParabolicGroup

/-! The multiplicative character of the real symplectic line parabolic. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups ClassicalFPP.SplitSymplecticEnd
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SplitSymplecticEnd

variable (n : ℕ) (i : Fin n)
local notation "P" => realLineParabolic n i
local notation "V" => (Fin n ⊕ Fin n) → ℝ
local notation "e₀" => (Pi.single (Sum.inl i) (1 : ℝ) : V)

/-- The scalar by which a parabolic matrix acts on its active isotropic line. -/
def realLineScalar (g : P) : ℝ :=
  g.val.val (Sum.inl i) (Sum.inl i)

theorem realLineScalar_action (g : P) :
    g.val.val *ᵥ e₀ = realLineScalar n i g • e₀ := by
  obtain ⟨a, ha⟩ := (mem_realLineParabolic_iff n i g.val).mp g.property
  have he := congrFun ha (Sum.inl i)
  have heq : a = realLineScalar n i g := by
    simpa [realLineScalar, Matrix.mulVec_single_one, Pi.single_apply,
      Pi.smul_apply, smul_eq_mul] using he.symm
  simpa only [← heq] using ha

theorem realLineScalar_ne_zero (g : P) : realLineScalar n i g ≠ 0 := by
  intro hz
  have he0 : e₀ ≠ (0 : V) := by
    intro he
    have h := congrFun he (Sum.inl i)
    simpa using h
  have hzero : g.val.val *ᵥ e₀ = (0 : V) := by
    simpa [hz] using realLineScalar_action n i g
  change g.val • e₀ = (0 : V) at hzero
  have hback := congrArg (fun v : V ↦ g.val⁻¹ • v) hzero
  exact he0 (by simpa using hback)

theorem realLineScalar_one : realLineScalar n i (1 : P) = 1 := by
  simp [realLineScalar]

theorem realLineScalar_mul (g h : P) :
    realLineScalar n i (g * h) =
      realLineScalar n i g * realLineScalar n i h := by
  have hvec : (g * h).val.val *ᵥ e₀ =
      (realLineScalar n i g * realLineScalar n i h) • e₀ := by
    change (g.val.val * h.val.val) *ᵥ e₀ = _
    rw [← Matrix.mulVec_mulVec, realLineScalar_action n i h,
      Matrix.mulVec_smul, realLineScalar_action n i g, smul_smul]
    rw [mul_comm (realLineScalar n i h) (realLineScalar n i g)]
  have he := congrFun ((realLineScalar_action n i (g * h)).symm.trans hvec)
    (Sum.inl i)
  simpa [Pi.smul_apply, Pi.single_apply] using he

/-- The line action as a nonzero real multiplicative character. -/
def realLineCharacter : P →* ℝˣ where
  toFun g := Units.mk0 (realLineScalar n i g) (realLineScalar_ne_zero n i g)
  map_one' := by
    apply Units.ext
    exact realLineScalar_one n i
  map_mul' g h := by
    apply Units.ext
    exact realLineScalar_mul n i g h

end ClassicalFPP.SplitSymplecticEnd
