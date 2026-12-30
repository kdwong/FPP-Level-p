import SharedGK.Modules.Basic
import Mathlib.Data.Int.Init
import Mathlib.Tactic.LinearCombination

/-! Scalar multipliers for the two parabolics at a real simple root. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular

set_option autoImplicit false
set_option maxHeartbeats 430000

private def orbit (z : ℂ) : Set ℂ := {x | ∃ n : ℤ, x = z + 2 * (n : ℂ)}

private theorem orbit_nonempty (z : ℂ) : (orbit z).Nonempty :=
  ⟨z, 0, by simp⟩

private def center (z : ℂ) : ℂ := (orbit_nonempty z).choose

private theorem center_add (z : ℂ) : center (z + 2) = center z := by
  have he : orbit (z + 2) = orbit z := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n + 1, by push_cast; ring⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n - 1, by push_cast; ring⟩
  exact congrArg (fun a : {s : Set ℂ // s.Nonempty} ↦ a.property.choose)
    (show (⟨orbit (z+2), orbit_nonempty _⟩ : {s : Set ℂ // s.Nonempty}) =
      ⟨orbit z, orbit_nonempty _⟩ from Subtype.ext he)

private theorem exists_degree (z : ℂ) : ∃ n : ℤ, z = center z + 2 * (n : ℂ) := by
  have h : center z ∈ orbit z := (orbit_nonempty z).choose_spec
  obtain ⟨n, hn⟩ := h
  exact ⟨-n, by rw [hn]; push_cast; ring⟩

private def degree (z : ℂ) : ℤ := (exists_degree z).choose

private theorem degree_spec (z : ℂ) : center z + 2 * (degree z : ℂ) = z :=
  (exists_degree z).choose_spec.symm

private theorem degree_add (z : ℂ) : degree (z+2) = degree z + 1 := by
  have h := degree_spec (z+2)
  rw [center_add] at h
  apply Int.cast_injective (α := ℂ)
  push_cast
  linear_combination (h - degree_spec z) / 2

private def product (r : ℂ → ℂˣ) (b : ℂ) (n : ℤ) : ℂˣ :=
  Int.inductionOn' (motive := fun _ ↦ ℂˣ) n 0 1
    (fun k _ u ↦ r (b + 2 * (k : ℂ)) * u)
    (fun k _ u ↦ (r (b + 2 * ((k - 1 : ℤ) : ℂ)))⁻¹ * u)

private theorem product_succ (r : ℂ → ℂˣ) (b : ℂ) (n : ℤ) :
    product r b (n+1) = r (b + 2 * (n : ℂ)) * product r b n := by
  by_cases hn : 0 ≤ n
  · unfold product
    rw [Int.inductionOn'_add_one hn]
  have hn' : n + 1 ≤ 0 := by omega
  have he : product r b (n+1-1) =
      (r (b + 2 * ((n+1-1 : ℤ) : ℂ)))⁻¹ * product r b (n+1) := by
    unfold product
    rw [Int.inductionOn'_sub_one hn']
  rw [add_sub_cancel_right] at he
  rw [he, mul_inv_cancel_left]

private theorem solution (r : ℂ → ℂˣ) :
    ∃ f : ℂ → ℂˣ, ∀ z, f (z+2) = r z * f z := by
  refine ⟨fun z ↦ product r (center z) (degree z), fun z ↦ ?_⟩
  dsimp only
  rw [center_add, degree_add, product_succ, degree_spec]

private theorem reflected_solution (r f : ℂ → ℂˣ)
    (hr : ∀ z, r (-z-2) = (r z)⁻¹)
    (hf : ∀ z, f (z+2) = r z * f z) (z : ℂ) :
    f (-(z+2)) = r z * f (-z) := by
  have h := hf (-z-2)
  rw [sub_add_cancel, hr] at h
  rw [show -(z+2) = -z-2 by ring, h, mul_inv_cancel_left]

private theorem reflection_integer (r f : ℂ → ℂˣ)
    (hr : ∀ z, r (-z-2) = (r z)⁻¹) (ho : r (-1) = 1)
    (hf : ∀ z, f (z+2) = r z * f z) (n : ℤ) :
    f (n : ℂ) = f (-(n : ℂ)) := by
  have h : ∀ k : ℕ, f (k : ℂ) = f (-(k : ℂ)) := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simp
    | one =>
      have he := hf (-1)
      rw [ho, one_mul, show (-1 : ℂ)+2 = 1 by ring] at he
      simpa only [Nat.cast_one] using he
    | more k ih _ =>
      rw [Nat.cast_add, Nat.cast_ofNat, hf, reflected_solution r f hr hf, ih]
  cases n with
  | ofNat n => simpa using h n
  | negSucc n => simpa using (h (n+1)).symm

private def preferred (z : ℂ) : ℂ :=
  (show ({center z, center (-z)} : Set ℂ).Nonempty from ⟨center z, by simp⟩).choose

private theorem preferred_congr (z w : ℂ)
    (h : ({center z, center (-z)} : Set ℂ) = {center w, center (-w)}) :
    preferred z = preferred w :=
  congrArg (fun a : {s : Set ℂ // s.Nonempty} ↦ a.property.choose)
    (show (⟨{center z, center (-z)}, ⟨center z, by simp⟩⟩ : {s : Set ℂ // s.Nonempty}) =
      ⟨{center w, center (-w)}, ⟨center w, by simp⟩⟩ from Subtype.ext h)

/-- An even solution of a difference equation with step two.
The only orbit fixed by reflection across the middle of a step has
trivial multiplier at that step. -/
theorem exists_even_solution (r : ℂ → ℂˣ)
    (hr : ∀ z, r (-z-2) = (r z)⁻¹) (ho : r (-1) = 1) :
    ∃ f : ℂ → ℂˣ, (∀ z, f (-z) = f z) ∧ ∀ z, f (z+2) = r z * f z := by
  obtain ⟨f, hf⟩ := solution r
  refine ⟨fun z ↦ if preferred z = center z then f z else f (-z), ?_, ?_⟩
  · intro z
    have hp : preferred (-z) = preferred z := by
      apply preferred_congr
      ext x
      simp [or_comm]
    have hm : preferred z = center z ∨ preferred z = center (-z) := by
      have hh : preferred z ∈ ({center z, center (-z)} : Set ℂ) :=
        (show ({center z, center (-z)} : Set ℂ).Nonempty from ⟨center z, by simp⟩).choose_spec
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hh
    dsimp only
    rw [hp, neg_neg]
    by_cases he : center z = center (-z)
    · have hn : z = ((degree z - degree (-z) : ℤ) : ℂ) := by
        have h := degree_spec z
        rw [he] at h
        push_cast
        linear_combination (degree_spec (-z) - h) / 2
      have heq := reflection_integer r f hr ho hf (degree z - degree (-z))
      rw [← hn] at heq
      rw [he, heq]
    · rcases hm with h | h
      · rw [h, if_pos rfl, if_neg he]
      · rw [h, if_pos rfl, if_neg (Ne.symm he)]
  · intro z
    have hn : center (-(z+2)) = center (-z) := by
      simpa only [show -(z+2)+2 = -z by ring] using (center_add (-(z+2))).symm
    have hp : preferred (z+2) = preferred z := by
      apply preferred_congr
      rw [center_add, hn]
    dsimp only
    rw [hp, center_add, hf, reflected_solution r f hr hf]
    split <;> rfl

end ClassicalFPP.OrdinaryInduction.Angular
