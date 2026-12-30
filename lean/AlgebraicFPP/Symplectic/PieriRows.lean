import ClassicalFPP.UnitaryBlockData

/-! The two one-box changes of dominant integral compact rows. -/

noncomputable section

set_option autoImplicit false

namespace ClassicalFPP.UnitaryPieri

variable {p q : ℕ}

def up (a : Fin p → ℤ) (i : Fin p) (j : Fin p) : ℤ :=
  a j + if j = i then 1 else 0

def down (a : Fin p → ℤ) (i : Fin p) (j : Fin p) : ℤ :=
  a j - if j = i then 1 else 0

def rows (a : Fin p → ℤ) (b : Fin q → ℤ) : UnitaryWeight p q :=
  ⟨fun i ↦ a i, fun j ↦ b j⟩

theorem integral_rows {μ : UnitaryWeight p q} (hμ : μ.IsDominantIntegral) :
    ∃ (a : Fin p → ℤ) (b : Fin q → ℤ), Antitone a ∧ Antitone b ∧ μ = rows a b := by
  obtain ⟨ht,hs,h₁,h₂⟩ := hμ
  choose a ha using h₁
  choose b hb using h₂
  refine ⟨a,b,?_,?_,?_⟩
  · intro i j h
    have e := ht h
    rw [ha,ha] at e
    exact_mod_cast e
  · intro i j h
    have e := hs h
    rw [hb,hb] at e
    exact_mod_cast e
  cases μ
  exact congrArg₂ UnitaryWeight.mk (funext ha) (funext hb)

theorem dominant_rows {a : Fin p → ℤ} {b : Fin q → ℤ} (ha : Antitone a) (hb : Antitone b) :
    (rows a b).IsDominantIntegral := by
  refine ⟨?_,?_,fun i ↦ ⟨a i,rfl⟩,fun j ↦ ⟨b j,rfl⟩⟩
  · intro i j hij
    exact Int.cast_le.mpr (ha hij)
  intro i j hij
  exact Int.cast_le.mpr (hb hij)

theorem up_dominant {a : Fin p → ℤ} (ha : Antitone a) {i : Fin p}
    (hi : UnitaryWeight.RaiseStrict (fun k ↦ (a k : ℝ)) i) : Antitone (up a i) := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | h
  · exact le_rfl
  have he := ha h.le
  by_cases hy : y = i
  · subst y
    have hk : a i < a x := Int.cast_lt.mp (hi x h)
    simp only [up, if_pos rfl, if_neg h.ne]
    omega
  simp only [up, if_neg hy]
  split <;> omega

theorem down_dominant {a : Fin p → ℤ} (ha : Antitone a) {i : Fin p}
    (hi : UnitaryWeight.LowerStrict (fun k ↦ (a k : ℝ)) i) : Antitone (down a i) := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | h
  · exact le_rfl
  have he := ha h.le
  by_cases hx : x = i
  · subst x
    have hk : a y < a i := Int.cast_lt.mp (hi y h)
    simp only [down, if_pos rfl, if_neg (Ne.symm h.ne)]
    omega
  simp only [down, if_neg hx]
  split <;> omega

theorem shift_plus (a : Fin p → ℤ) (b : Fin q → ℤ) (i : Fin p) (j : Fin q) :
    (rows a b).shift .plus i j = rows (up a i) (down b j) := by
  simp only [UnitaryWeight.shift, rows, down, up, if_pos rfl, UnitaryWeight.mk.injEq]
  constructor <;> funext x <;> split_ifs <;> simp

theorem shift_minus (a : Fin p → ℤ) (b : Fin q → ℤ) (i : Fin p) (j : Fin q) :
    (rows a b).shift .minus i j = rows (down a i) (up b j) := by
  simp only [UnitaryWeight.shift, rows, down, up, reduceCtorEq, if_false,
    UnitaryWeight.mk.injEq]
  constructor <;> funext x <;> split_ifs <;> simp [sub_eq_add_neg]

end ClassicalFPP.UnitaryPieri
