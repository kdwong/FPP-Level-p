import ClassicalFPP.SectionNineMeans

/-! Separation in Proposition 9.2. The real residual factors have a single
list, so the two signs in the indexing are allowed to give the same entry. -/
noncomputable section
namespace ClassicalFPP.SectionNine

variable {ι κ : Type*} {Λ a : ι → ℝ}

/-- The coordinates of the infinitesimal character and of the angular
grading in terms of the spherical factors. -/
structure SpectralData (Λ a : ι → ℝ) (κ : Type*) where
  factor : κ → Factor
  index (k : κ) : Bool → Fin ((factor k).n + 1) → ι
  spectrum (k : κ) (b i) : Λ (index k b i) = (factor k).entry b i
  angular (k : κ) (b i) : a (index k b i) = (factor k).mean b
  cover (j : ι) : ∃ k b i, index k b i = j

namespace SpectralData
variable (D : SpectralData Λ a κ)

include D in
theorem symmetric (j : ι) : -Λ j ∈ Set.range Λ := by
  obtain ⟨k,b,i,rfl⟩ := D.cover j
  exact ⟨D.index k (!b) (Fin.rev i), by rw [D.spectrum, D.spectrum, Factor.entry_rev]⟩

theorem entry_mem (k : κ) (b i) : (D.factor k).entry b i ∈ Set.range Λ :=
  ⟨_, D.spectrum k b i⟩

/-- A noncentral compact grading whose parabolic contains the angular
parabolic and whose radical pairs strictly positively with Λ. -/
structure Outer (z : ι → ℝ) : Prop where
  proper : ∃ i j, z j < z i
  compact (k b i j) : z (D.index k (!b) i) = -z (D.index k b j)
  residual (k b i) : (D.factor k).kind = .real ∨ (D.factor k).kind = .quaternionic →
    z (D.index k b i) = 0
  contains (i j) : a j ≤ a i → z j ≤ z i
  positive (i j) : z j < z i → Λ j < Λ i

theorem outer (G : Gap Λ 1) (hf : ∀ k, (D.factor k).Bounded) : D.Outer G.direction := by
  have he (i : ι) : G.direction i = G.grade (a i) := by
    obtain ⟨k,b,j,rfl⟩ := D.cover i
    rw [Gap.direction, D.spectrum, D.angular]
    exact (D.factor k).grade_mean G (D.entry_mem k) (hf k) b j
  constructor
  · obtain ⟨i,hi⟩ := G.upper
    obtain ⟨j,hj⟩ := D.symmetric i
    refine ⟨i,j,?_⟩
    change G.grade (Λ j) < G.grade (Λ i)
    rw [hj, G.grade_neg, G.grade_upper hi.ge]
    norm_num
  · intro k b i j
    simp only [Gap.direction, D.spectrum]
    exact (D.factor k).opposite G (D.entry_mem k) (hf k) b i j
  · intro k b i hk
    rw [Gap.direction, D.spectrum]
    exact (D.factor k).residual G (D.entry_mem k) (hf k) hk b i
  · intro i j h
    rw [he i, he j]
    exact G.grade_mono h
  · intro i j h
    exact sub_pos.mp (lt_trans zero_lt_one (G.separated h))

/-- If the proper good-range case is excluded, an ambient gap of width
greater than one forces a gap of width greater than dim_R F in a factor. -/
theorem violating {m : ℕ} {Λ a : Fin (m+1) → ℝ} (D : SpectralData Λ a κ)
    (hΛ : Antitone Λ) (i : Fin m) (hi : 1 < Λ i.castSucc - Λ i.succ)
    (hno : ∀ z, ¬D.Outer z) :
    ∃ k, ∃ j : Fin (D.factor k).n, (D.factor k).kind.dimension <
      (D.factor k).ν j.castSucc - (D.factor k).ν j.succ := by
  have hem (j : Fin (m+1)) : Λ j ≤ Λ i.succ ∨ Λ i.castSucc ≤ Λ j := by
    rcases le_or_gt j i.castSucc with hj | hj
    · exact Or.inr (hΛ hj)
    · exact Or.inl (hΛ (Fin.castSucc_lt_iff_succ_le.mp hj))
  obtain ⟨G⟩ := exists_gap zero_le_one D.symmetric hi ⟨_,rfl⟩ ⟨_,rfl⟩ hem
  by_contra! h
  exact hno _ (D.outer G h)

end SpectralData
end ClassicalFPP.SectionNine
