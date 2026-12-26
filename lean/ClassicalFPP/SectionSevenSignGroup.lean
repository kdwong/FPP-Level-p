import ClassicalFPP.SectionSixAxisCharacters
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.Index
import Mathlib.Data.Complex.Basic
import Mathlib.RepresentationTheory.Character

/-! The group of simultaneous sign changes in the minimal spin parabolic. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix Module Representation
set_option autoImplicit false
namespace ClassicalFPP.SectionSeven

abbrev Signs (c : ℕ) := ↥(evenAxisSigns (Fin c))

variable {c : ℕ}

theorem signs_card (hc : 0 < c) : Nat.card (Signs c) * 2 = 2 ^ c := by
  let det : (Fin c → ℤˣ) →* ℤˣ := axisSignDet
  have hs : Function.Surjective det := by
    intro s
    refine ⟨fun i ↦ if i = (⟨0,hc⟩ : Fin c) then s else 1, ?_⟩
    change (∏ i : Fin c, if i = (⟨0,hc⟩ : Fin c) then s else 1) = s
    simp
  have h := det.ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hs, Subgroup.card_top,
    Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int,
    Nat.card_eq_fintype_card (α := Fin c → ℤˣ), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_units_int] at h
  exact h

/-- The full sign change in even split rank. -/
def allMinus (h : c % 2 = 0) : Signs c :=
  ⟨fun _ ↦ -1, by
    change (∏ _ : Fin c, (-1 : ℤˣ)) = 1
    simpa using (Nat.even_iff.mpr h).neg_one_pow (α := ℤˣ)⟩

theorem allMinus_ne (hc : 0 < c) (h : c % 2 = 0) : allMinus h ≠ 1 := by
  intro he
  have : (-1 : ℤˣ) = 1 := congrFun (congrArg Subtype.val he) ⟨0,hc⟩
  exact absurd (congrArg Units.val this) (by norm_num)

theorem signs_inv (s : Signs c) : s⁻¹ = s := by
  exact inv_eq_of_mul_eq_one_right (Subtype.ext (funext fun i ↦ Int.units_mul_self (s.val i)))

theorem flipped {s : Signs c} (h : s ≠ 1) : ∃ i, s.val i = -1 := by
  by_contra! hn
  exact h (Subtype.ext (funext fun i ↦ (Int.units_eq_one_or (s.val i)).resolve_right (hn i)))

theorem unflipped {s : Signs c} (h : c % 2 = 0) (hn : s ≠ allMinus h) :
    ∃ i, s.val i = 1 := by
  by_contra! hn'
  exact hn (Subtype.ext (funext fun i ↦ (Int.units_eq_one_or (s.val i)).resolve_left (hn' i)))

/-- The one-dimensional representation associated to a sign character. -/
def signLine (χ : Signs c →* ℤˣ) : Representation ℂ (Signs c) ℂ where
  toFun g := ((χ g).val : ℂ) • (1 : End ℂ ℂ)
  map_one' := by simp
  map_mul' a b := by simp [smul_smul, mul_comm]

theorem signLine_char (χ : Signs c →* ℤˣ) (s : Signs c) :
    (signLine χ).character s = ((χ s).val : ℂ) := by
  change LinearMap.trace ℂ ℂ (((χ s).val : ℂ) • (1 : End ℂ ℂ)) = _
  simp

/-- The dimension of a spinor in odd dimension or a half-spinor in even
dimension. In dimension zero the residual space is the genuine line. -/
def spinDimension (n : ℕ) : ℕ := 2 ^ ((n - 1) / 2)

theorem spinDimension_pos (n : ℕ) : 0 < spinDimension n := by
  unfold spinDimension
  positivity

theorem spin_dimension_count {d t : ℕ} (hc : 0 < c) (hd : d = 0 ∨ d % 2 = 1)
    (hdim : t * spinDimension d = spinDimension (c + d) * spinDimension c) :
    (d ≠ 0 ∨ c % 2 = 1 → t = Nat.card (Signs c)) ∧
    (d = 0 → c % 2 = 0 → t * 2 = Nat.card (Signs c)) := by
  have h := signs_card hc
  unfold spinDimension at hdim
  rw [← pow_add] at hdim
  constructor
  · intro he
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ ((d-1)/2) by positivity)
    rw [hdim]
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by decide)
    rw [← pow_succ, mul_right_comm (Nat.card _) _ 2, h, ← pow_add]
    congr 1
    omega
  intro h0 he
  subst d
  simp only [Nat.zero_sub, Nat.zero_div, pow_zero, mul_one, Nat.add_zero] at hdim
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by decide)
  rw [hdim, ← pow_succ, ← pow_succ, h]
  congr 1
  omega

end ClassicalFPP.SectionSeven
