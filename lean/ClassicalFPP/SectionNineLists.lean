import ClassicalFPP.SectionNineGap

/-! The three sorts of spherical factors in Proposition 9.2, with exponents on the real diagonal. -/
noncomputable section
namespace ClassicalFPP.SectionNine

/-- The angular degree is the numerator of the shift of the two complex lists. -/
inductive FactorKind
  | real
  | complex (a : ℝ)
  | quaternionic

namespace FactorKind

def dimension : FactorKind → ℝ
  | real => 1
  | complex _ => 2
  | quaternionic => 4

def scale : FactorKind → ℝ
  | real => 1
  | _ => 2

def shift : FactorKind → ℝ
  | real => 0
  | complex a => a / 2
  | quaternionic => 1 / 2

def center : FactorKind → ℝ
  | complex a => a / 2
  | _ => 0

theorem dimension_pos (k : FactorKind) : 0 < k.dimension := by
  cases k <;> norm_num [dimension]

end FactorKind

/-- An ordered Hermitian spherical parameter, before division by two in the complex
and quaternionic cases. Singleton factors are allowed. -/
structure Factor where
  kind : FactorKind
  n : ℕ
  ν : Fin (n+1) → ℝ
  order : Antitone ν
  symmetry (i) : ν (Fin.rev i) = -ν i

namespace Factor
variable (F : Factor)

def entry (b : Bool) (i : Fin (F.n+1)) : ℝ :=
  F.ν i / F.kind.scale + if b then F.kind.shift else -F.kind.shift

def mean (b : Bool) : ℝ := if b then F.kind.center else -F.kind.center

def Bounded : Prop := ∀ i : Fin F.n, F.ν i.castSucc - F.ν i.succ ≤ F.kind.dimension

theorem entry_rev (b : Bool) (i : Fin (F.n+1)) :
    F.entry (!b) (Fin.rev i) = -F.entry b i := by
  cases b <;> simp [entry, F.symmetry, neg_div, add_comm]

theorem mean_neg (b : Bool) : F.mean (!b) = -F.mean b := by cases b <;> simp [mean]

variable {ι : Type*} {Λ : ι → ℝ} (G : Gap Λ 1)
  (h : ∀ b i, F.entry b i ∈ Set.range Λ)

include h in
theorem shifted_eq (hk : F.kind = .quaternionic) (i : Fin (F.n+1)) :
    G.grade (F.entry false i) = G.grade (F.entry true i) := by
  apply G.same_grade (h _ _) (h _ _)
  simp only [entry, hk, FactorKind.shift, Bool.false_eq_true, if_false, if_true]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

include h in
theorem step (hf : F.Bounded) (b : Bool) (i : Fin F.n) :
    G.grade (F.entry b i.castSucc) = G.grade (F.entry b i.succ) := by
  have hl := F.order (Fin.castSucc_lt_succ (i := i)).le
  have hu := hf i
  cases hk : F.kind with
  | real =>
    apply G.same_grade (h _ _) (h _ _)
    simp only [entry, hk, FactorKind.dimension, FactorKind.scale] at hu ⊢
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  | complex a =>
    apply G.same_grade (h _ _) (h _ _)
    simp only [entry, hk, FactorKind.dimension, FactorKind.scale] at hu ⊢
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  | quaternionic =>
    have hc : G.grade (F.entry false i.castSucc) = G.grade (F.entry true i.succ) := by
      apply G.same_grade (h _ _) (h _ _)
      simp only [entry, hk, FactorKind.dimension, FactorKind.scale, FactorKind.shift,
        Bool.false_eq_true, if_false, if_true] at hu ⊢
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    cases b
    · exact hc.trans (F.shifted_eq G h hk _).symm
    · exact (F.shifted_eq G h hk _).symm.trans hc

include h in
theorem constant_grade (hf : F.Bounded) (b : Bool) (i j : Fin (F.n+1)) :
    G.grade (F.entry b i) = G.grade (F.entry b j) := by
  have he (k : Fin (F.n+1)) : G.grade (F.entry b 0) = G.grade (F.entry b k) := by
    induction k using Fin.induction with
    | zero => rfl
    | succ k ih => exact ih.trans (F.step G h hf b k)
  exact (he i).symm.trans (he j)

end Factor
end ClassicalFPP.SectionNine
