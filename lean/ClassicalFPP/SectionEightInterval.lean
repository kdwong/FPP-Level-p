import ClassicalFPP.SectionEightOrder
import Mathlib.Data.Finset.Max

/-! The retained interval and its admissible outward directions. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight

/-- Twice the sites of the character $\det^{t/2}$ of a block of length $d$. -/
def block (d : ℕ) (t : ℤ) (i : ℕ) : ℤ := 2 * (d : ℤ) - 2 + t - 4 * i

variable {ι : Type*} (S : Sites ι)

/-- The empty interval and the isolated zero have character zero.
A half-integral interval starts with two opposite signs of radii one and three. -/
structure Retains (d : ℕ) (t : ℤ) : Prop where
  bound : -1 ≤ t ∧ t ≤ 1
  short : d < 2 → t = 0
  occurs (i : ℕ) (hi : i < d) : ∃ j, S.val j = block d t i

variable {S} {d : ℕ} {t : ℤ} (R : Retains S d t)

namespace Retains

theorem empty (S : Sites ι) : Retains S 0 0 :=
  ⟨by omega,fun _ ↦ rfl, fun i h ↦ by omega⟩

noncomputable def index (i : Fin d) : ι := (R.occurs i i.isLt).choose

theorem val_index (i : Fin d) : S.val (R.index i) = block d t i :=
  (R.occurs i i.isLt).choose_spec

theorem injective : Function.Injective R.index := by
  intro i j h
  have he := congrArg S.val h
  rw [R.val_index,R.val_index] at he
  unfold block at he
  exact Fin.ext (by omega)

include R in
theorem length_le [Fintype ι] : d ≤ Fintype.card ι := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ R.injective

include R in
theorem extend_pair (ht : t = 0)
    (hp : ∃ i, S.val i = 2 * (d : ℤ) + 2)
    (hn : ∃ i, S.val i = -2 * (d : ℤ) - 2) : Retains S (d+2) 0 := by
  refine ⟨by omega,fun _ ↦ rfl,?_⟩
  intro i hi
  rcases eq_or_ne i 0 with he|he
  · obtain ⟨j,hj⟩ := hp
    exact ⟨j,by unfold block; omega⟩
  rcases eq_or_ne i (d+1) with hl|hl
  · obtain ⟨j,hj⟩ := hn
    exact ⟨j,by unfold block; omega⟩
  obtain ⟨j,hj⟩ := R.occurs (i-1) (by omega)
  exact ⟨j,by unfold block at *; omega⟩

include R in
theorem extend_right (ht : t = 1)
    (hn : ∃ i, S.val i = -2 * (d : ℤ) - 1) : Retains S (d+1) (-1) := by
  refine ⟨by omega,by intro h; have := R.short (by omega); omega,?_⟩
  intro i hi
  rcases eq_or_ne i d with he|he
  · obtain ⟨j,hj⟩ := hn
    exact ⟨j,by unfold block; omega⟩
  obtain ⟨j,hj⟩ := R.occurs i (by omega)
  exact ⟨j,by unfold block at *; omega⟩

include R in
theorem extend_left (ht : t = -1)
    (hp : ∃ i, S.val i = 2 * (d : ℤ) + 1) : Retains S (d+1) 1 := by
  refine ⟨by omega,by intro h; have := R.short (by omega); omega,?_⟩
  intro i hi
  rcases eq_or_ne i 0 with he|he
  · obtain ⟨j,hj⟩ := hp
    exact ⟨j,by unfold block; omega⟩
  obtain ⟨j,hj⟩ := R.occurs (i-1) (by omega)
  exact ⟨j,by unfold block at *; omega⟩

end Retains

/-- The longest interval of the stipulated form. -/
structure Longest (S : Sites ι) (d : ℕ) (t : ℤ) : Prop extends Retains S d t where
  maximal {m : ℕ} {u : ℤ} : Retains S m u → m ≤ d

theorem Sites.exists_longest [Fintype ι] (S : Sites ι) : ∃ d t, Longest S d t := by
  let I := (Finset.range (Fintype.card ι + 1)).filter fun m ↦ ∃ u, Retains S m u
  have h : I.Nonempty := ⟨0,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),0,Retains.empty S⟩⟩
  obtain ⟨t,hR⟩ := (Finset.mem_filter.mp (I.max'_mem h)).2
  refine ⟨I.max' h,t,hR,?_⟩
  intro m u R
  exact Finset.le_max' I m (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le R.length_le),u,R⟩)

namespace Longest
variable (L : Longest S d t)

include L in
/-- For the prescribed character there is a direction $\epsilon$ with
$\epsilon t\leq 0$ in which the compact boundary is strict. -/
theorem direction : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ε*t ≤ 0 ∧
    ∀ i, S.val i ≠ ε * (2 * (d : ℤ) + 2) + t := by
  have := L.bound
  rcases show t = -1 ∨ t = 0 ∨ t = 1 by omega with ht|ht|ht
  · refine ⟨1,Or.inl rfl,by omega,fun i hi ↦ ?_⟩
    have := L.maximal (L.extend_left ht ⟨i,by omega⟩)
    omega
  · by_cases h : ∃ i, S.val i = 2 * (d : ℤ) + 2
    · refine ⟨-1,Or.inr rfl,by omega,fun i hi ↦ ?_⟩
      have := L.maximal (L.extend_pair ht h ⟨i,by omega⟩)
      omega
    exact ⟨1,Or.inl rfl,by omega,fun i hi ↦ h ⟨i,by omega⟩⟩
  refine ⟨-1,Or.inr rfl,by omega,fun i hi ↦ ?_⟩
  have := L.maximal (L.extend_right ht ⟨i,by omega⟩)
  omega

end Longest
end ClassicalFPP.SectionEight
