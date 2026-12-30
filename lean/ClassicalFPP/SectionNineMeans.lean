import ClassicalFPP.SectionNineLists

/-! The coarser grading is a function of the angular coordinates. -/
noncomputable section
namespace ClassicalFPP.SectionNine

variable {ι : Type*} {Λ : ι → ℝ} (G : Gap Λ 1)

theorem Gap.grade_zero : G.grade 0 = 0 := by simp [Gap.grade]

theorem Gap.grade_between {x y z : ℝ} (hxy : G.grade x = G.grade y) (h : x+y = z+z) :
    G.grade x = G.grade z := by
  rcases le_total x y with he | he
  · exact le_antisymm (G.grade_mono (by linarith))
      ((G.grade_mono (show z ≤ y by linarith)).trans_eq hxy.symm)
  · exact le_antisymm (hxy.trans_le (G.grade_mono (by linarith)))
      (G.grade_mono (by linarith))

namespace Factor

variable (F : Factor) (h : ∀ b i, F.entry b i ∈ Set.range Λ)

include h in
theorem grade_mean (hf : F.Bounded) (b : Bool) (i : Fin (F.n+1)) :
    G.grade (F.entry b i) = G.grade (F.mean b) := by
  have he := F.constant_grade G h hf b i (Fin.rev i)
  by_cases hk : F.kind = .quaternionic
  · have ht : G.grade (F.entry b (Fin.rev i)) = G.grade (F.entry (!b) (Fin.rev i)) := by
      cases b
      · exact F.shifted_eq G h hk _
      · exact (F.shifted_eq G h hk _).symm
    rw [F.entry_rev, G.grade_neg] at ht
    have h₀ : F.mean b = 0 := by simp [mean, hk, FactorKind.center]
    rw [h₀, G.grade_zero]
    linarith
  apply G.grade_between he
  have ha : F.kind.shift = F.kind.center := by cases e : F.kind <;> simp_all [FactorKind.shift,
    FactorKind.center]
  unfold mean entry
  rw [F.symmetry, neg_div, ha]
  linarith

include h in
theorem residual (hf : F.Bounded) (hk : F.kind = .real ∨ F.kind = .quaternionic)
    (b : Bool) (i : Fin (F.n+1)) : G.grade (F.entry b i) = 0 := by
  rw [F.grade_mean G h hf b i]
  rcases hk with hk | hk <;> simp [mean, hk, FactorKind.center, G.grade_zero]

include h in
theorem opposite (hf : F.Bounded) (b : Bool) (i j : Fin (F.n+1)) :
    G.grade (F.entry (!b) i) = -G.grade (F.entry b j) := by
  rw [F.grade_mean G h hf, F.grade_mean G h hf, F.mean_neg, G.grade_neg]

end Factor
end ClassicalFPP.SectionNine
