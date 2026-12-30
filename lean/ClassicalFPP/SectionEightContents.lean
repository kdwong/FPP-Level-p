import ClassicalFPP.SectionEightSites

/-! The folded contents in type D, counted with their multiplicities. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight.Sites
variable {ι : Type*} [Fintype ι] (S : Sites ι)

def below (i : ι) : Finset ι := Finset.univ.filter fun j ↦ S.radius j < S.radius i
def through (i : ι) : Finset ι := Finset.univ.filter fun j ↦ S.radius j ≤ S.radius i
def tie (i : ι) : Finset ι := Finset.univ.filter fun j ↦ S.radius j = S.radius i

@[simp] theorem mem_below (i j : ι) : j ∈ S.below i ↔ S.radius j < S.radius i := by
  simp [below]
@[simp] theorem mem_through (i j : ι) : j ∈ S.through i ↔ S.radius j ≤ S.radius i := by
  simp [through]
@[simp] theorem mem_tie (i j : ι) : j ∈ S.tie i ↔ S.radius j = S.radius i := by
  simp [tie]

theorem cardinality (i : ι) : (S.through i).card = (S.below i).card + (S.tie i).card := by
  have h : S.through i = S.below i ∪ S.tie i := by
    ext j
    simp only [mem_through, Finset.mem_union, mem_below, mem_tie, le_iff_lt_or_eq]
  rw [h, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun j hl he ↦
    ((S.mem_below i j).mp hl).ne ((S.mem_tie i j).mp he)

theorem tie_bounds (i : ι) : 1 ≤ (S.tie i).card ∧ (S.tie i).card ≤ 2 := by
  have h : (S.tie i).image S.val ⊆ {S.radius i,-S.radius i} := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    rw [← (S.mem_tie i j).mp hj]
    simpa only [Finset.mem_insert, Finset.mem_singleton] using S.sign j
  refine ⟨Finset.card_pos.mpr ⟨i,by simp⟩,?_⟩
  have h' := Finset.card_le_card h
  rw [Finset.card_image_of_injective _ S.injective] at h'
  exact h'.trans ((Finset.card_insert_le _ _).trans (by simp))

/-- Twice the average of the entries obtained after subtraction of
$(n-1,n-2,\ldots,0)$ at all positions of a given absolute site. -/
def twiceContent (i : ι) : ℤ :=
  S.radius i + 1 - (S.below i).card - (S.through i).card

def content (i : ι) : ℝ := (S.twiceContent i : ℝ) / 2

theorem content_formula (i : ι) :
    S.content i = (S.radius i : ℝ) / 2 - (S.below i).card - ((S.tie i).card - 1 : ℝ) / 2 := by
  unfold content twiceContent
  rw [S.cardinality]
  push_cast
  linarith

theorem through_bound (i : ι) : 2 * ((S.through i).card : ℤ) ≤ S.radius i + 2 := by
  have h := S.radius_nonneg i
  have e := S.interval_bound (S.through i) (-S.radius i) (S.radius i) (by omega)
    fun j hj ↦ abs_le.mp ((S.mem_through _ _).mp hj)
  omega

theorem singleton_bound (i : ι) (hi : 0 < S.radius i) (hs : (S.tie i).card = 1) :
    2 * ((S.through i).card : ℤ) ≤ S.radius i + 1 := by
  have h (j : ι) (hj : j ∈ S.through i) : j = i ∨ S.radius j < S.radius i := by
    rcases ((S.mem_through _ _).mp hj).lt_or_eq with ht|he
    · exact Or.inr ht
    exact Or.inl (Finset.card_le_one.mp hs.le j ((S.mem_tie i j).mpr he) i (by simp))
  rcases S.sign i with he|he
  · have e := S.interval_bound (S.through i) (1-S.radius i) (S.radius i) (by omega) (by
      intro j hj
      rcases h j hj with rfl|hlt
      · omega
      have := abs_lt.mp hlt
      omega)
    omega
  have e := S.interval_bound (S.through i) (-S.radius i) (S.radius i-1) (by omega) (by
    intro j hj
    rcases h j hj with rfl|hlt
    · omega
    have := abs_lt.mp hlt
    omega)
  omega

theorem positive (i : ι) (hi : 0 < S.radius i) : 0 < S.twiceContent i := by
  have := S.cardinality i
  have := S.tie_bounds i
  have := S.through_bound i
  unfold twiceContent
  by_cases h : (S.tie i).card = 1
  · have := S.singleton_bound i hi h
    omega
  omega

theorem zero (i : ι) (hi : S.radius i = 0) : S.twiceContent i = 0 := by
  have := S.cardinality i
  have := S.tie_bounds i
  have := S.through_bound i
  unfold twiceContent
  omega

theorem nonnegative (i : ι) : 0 ≤ S.content i := by
  have h : 0 ≤ S.twiceContent i := by
    rcases (S.radius_nonneg i).eq_or_lt with e|e
    · exact (S.zero i e.symm).ge
    exact (S.positive i e).le
  exact div_nonneg (by exact_mod_cast h) (by norm_num)

theorem content_zero_iff (i : ι) : S.content i = 0 ↔ S.val i = 0 := by
  have he : S.radius i = 0 ↔ S.val i = 0 := abs_eq_zero
  rw [← he, content]
  constructor
  · intro h
    by_contra hne
    have hp : (0 : ℝ) < S.twiceContent i := by
      exact_mod_cast S.positive i (lt_of_le_of_ne (S.radius_nonneg i) (Ne.symm hne))
    linarith
  intro h
  simp [S.zero i h]

end ClassicalFPP.SectionEight.Sites
