import ClassicalFPP.SectionFiveMinusculeCoroots

/-! All positive long-root operators annihilate an original highest vector. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

variable (n : ℕ)
local notation "g" => LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ
local notation "h" => minusculeCartan (I := Fin (n + 1))

/-- Every prescribed positive long-root vector belongs to the established positive algebra. -/
theorem minusculeLongRoot_mem_positive (i : Fin (n + 1)) :
    minusculeLongRoot i ∈ minusculePositiveAlgebra n := by
  obtain ⟨b, s, H, hcoord, hbase, _, hpos⟩ := exists_minusculePositiveAlgebra n
  have hSimple (j : Fin (n + 1)) : 0 < (minusculeSimpleWeight j H).re := by
    let a := s.symm j
    have hp := (hbase a.val).mp (b.isPos_of_mem_support a.property)
    change 0 < ((IsKilling.rootSystem h).root a H).re at hp
    rw [hcoord a] at hp
    simpa only [a, s.apply_symm_apply] using hp
  have hc (j : Fin (n + 1)) : 0 < (minusculeCartanCoordinate j H).re := by
    induction j using Fin.reverseInduction with
    | last =>
      have hp := hSimple (Fin.last n)
      simp only [minusculeSimpleWeight, Fin.val_last, Nat.lt_irrefl, if_false,
        LinearMap.smul_apply, smul_eq_mul] at hp
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hp
      linarith
    | cast j ih =>
      have hj : j.val + 1 < n + 1 := Nat.add_lt_add_right j.isLt 1
      have hp := hSimple j.castSucc
      simp only [minusculeSimpleWeight, Fin.val_castSucc, hj, if_true,
        Fin.orderSucc_castSucc, LinearMap.sub_apply, Complex.sub_re] at hp
      linarith
  have hp : 0 < (((2 : ℂ) • minusculeCartanCoordinate i) H).re := by
    simpa [LinearMap.smul_apply, smul_eq_mul, Complex.mul_re] using mul_pos (by norm_num : (0 : ℝ) < 2) (hc i)
  rw [hpos]
  apply LieSubmodule.mem_iSup_of_mem ((2 : ℂ) • minusculeCartanCoordinate i : Module.Dual ℂ h)
  apply LieSubmodule.mem_iSup_of_mem hp
  exact LieModule.weightSpace_le_genWeightSpace g _ (minusculeLongRoot_weight i)

/-- The original highest-vector condition annihilates every positive long root. -/
theorem minuscule_highest_longRoot_annihilates
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    (χ : Module.Dual ℂ h) (u : V)
    (hu : IsHighestWeightVector h (minusculePositiveAlgebra n) χ u) (i : Fin (n + 1)) :
    ⁅minusculeLongRoot i, u⁆ = 0 :=
  hu.2.2 _ (minusculeLongRoot_mem_positive n i)

end ClassicalFPP.SectionFive
