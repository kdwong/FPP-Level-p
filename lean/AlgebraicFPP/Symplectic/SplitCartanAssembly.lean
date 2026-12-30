import AlgebraicFPP.Symplectic.SplitCartan

/-! Assembly of the Cartan parameter from its absolute-content fibres. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 580000

namespace ClassicalFPP.SectionFour.RealFineSupport

variable {ι : Type} [Fintype ι]

theorem partition_map {β : Type} (f : ι → β) (p q r : ι → Prop)
    [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (he : ∀ i, r i ↔ p i ∨ q i) (hd : ∀ i, p i → ¬ q i) :
    (Finset.univ.filter r).val.map f =
      (Finset.univ.filter p).val.map f + (Finset.univ.filter q).val.map f := by
  have h : Disjoint (Finset.univ.filter p) (Finset.univ.filter q) :=
    Finset.disjoint_left.mpr fun i hi hi' ↦ hd i (Finset.mem_filter.mp hi).2
      (Finset.mem_filter.mp hi').2
  have e : Finset.univ.filter r =
      (Finset.univ.filter p).disjUnion (Finset.univ.filter q) h := by
    ext i
    simp [he]
  rw [e,← Multiset.map_add]
  rfl

theorem constant_profile (c : ι → ℝ) (a : ℝ) :
    (Finset.univ.filter fun i ↦ c i = a).val.map c =
      Multiset.replicate (Finset.univ.filter fun i ↦ c i = a).card a := by
  rw [← Finset.card_val,← Multiset.map_const']
  exact Multiset.map_congr rfl fun _ hi ↦ (Finset.mem_filter.mp (Finset.mem_val.mp hi)).2

theorem compact_fibre (c : ι → ℝ) (a : ℝ) (ha : 0 < a) :
    (Finset.univ.filter fun i ↦ |c i| = a).val.map c =
      Multiset.replicate (Finset.univ.filter fun i ↦ c i = a).card a +
      Multiset.replicate (Finset.univ.filter fun i ↦ c i = -a).card (-a) := by
  rw [← constant_profile,← constant_profile]
  refine partition_map c _ _ _ (fun i ↦ ?_) (fun i hi hj ↦ ?_)
  · exact abs_eq ha.le
  · linarith

/-- Union of parameters supported at disjoint absolute contents. -/
def join (d e : RealFineSupport) (h : ∀ x ∈ d.compact, -x ∉ e.compact) :
    RealFineSupport where
  single := d.single + e.single
  planes := d.planes + e.planes
  lines := d.lines + e.lines
  regular := by
    intro x hx hn
    rcases Multiset.mem_add.mp hx with hx|hx <;>
      rcases Multiset.mem_add.mp hn with hn|hn
    · exact d.regular x hx hn
    · exact h x (d.single_in_compact hx) (e.single_in_compact hn)
    · exact h (-x) (d.single_in_compact hn) (by rw [neg_neg]; exact e.single_in_compact hx)
    · exact e.regular x hx hn
  positive := fun z hz ↦ (Multiset.mem_add.mp hz).elim (d.positive z) (e.positive z)
  dominant := fun z hz ↦ (Multiset.mem_add.mp hz).elim (d.dominant z) (e.dominant z)

theorem compact_join (d e : RealFineSupport) (h : ∀ x ∈ d.compact, -x ∉ e.compact) :
    (join d e h).compact = d.compact + e.compact := by
  simp only [compact,join,Multiset.map_add,Multiset.card_add,Multiset.replicate_add]
  ac_rfl

theorem signed_join (d e : RealFineSupport) (h : ∀ x ∈ d.compact, -x ∉ e.compact) :
    (join d e h).signedBlocks = d.signedBlocks + e.signedBlocks := by
  simp only [signedBlocks,join,Multiset.map_add]
  ac_rfl

def lineCartan (l : Multiset (Bool × ℝ)) : RealFineSupport :=
  ⟨0,0,l,by simp,by simp,by simp⟩

/-- For a negative compact coordinate reverse both coordinates. -/
def signedPair (c v : ι → ℝ) (i : ι) : ℝ × ℝ :=
  (|c i|, if 0 < c i then v i else -v i)

def RealizesFibre (c v : ι → ℝ) (a : ℝ) (d : RealFineSupport) : Prop :=
  d.lines = 0 ∧ d.compact = (Finset.univ.filter fun i ↦ |c i| = a).val.map c ∧
  d.signedBlocks = (Finset.univ.filter fun i ↦ |c i| = a).val.map (signedPair c v)

def RealizesLevels (c v : ι → ℝ) (A : Finset ℝ) (l : Multiset (Bool × ℝ))
    (d : RealFineSupport) : Prop :=
  d.lines = l ∧ d.compact = (Finset.univ.filter fun i ↦ |c i| ∈ A ∨ c i = 0).val.map c ∧
  d.signedBlocks = (Finset.univ.filter fun i ↦ |c i| ∈ A).val.map (signedPair c v)

variable {c v : ι → ℝ} {A : Finset ℝ} {l : Multiset (Bool × ℝ)}

theorem insert_level {a : ℝ} (ha : 0 < a) (hne : a ∉ A)
    {d e : RealFineSupport} (hd : RealizesFibre c v a d) (he : RealizesLevels c v A l e) :
    ∃ f, RealizesLevels c v (insert a A) l f := by
  have sep (i : ι) (hi : |c i| = a) : ¬ (|c i| ∈ A ∨ c i = 0) := by
    rintro (hm|hz)
    · exact hne (hi ▸ hm)
    · rw [hz,abs_zero] at hi
      exact ha.ne hi
  have hs : ∀ x ∈ d.compact, -x ∉ e.compact := by
    rw [hd.2.1,he.2.1]
    intro x hx hn
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨j,hj,hji⟩ := Multiset.mem_map.mp hn
    have hj' := (Finset.mem_filter.mp (Finset.mem_val.mp hj)).2
    rw [hji,abs_neg,neg_eq_zero] at hj'
    exact sep i (Finset.mem_filter.mp (Finset.mem_val.mp hi)).2 hj'
  refine ⟨join d e hs,by simp only [join,hd.1,he.1,zero_add],?_,?_⟩
  · rw [compact_join,hd.2.1,he.2.1]
    exact (partition_map c _ _ _ (by intro i; simp only [Finset.mem_insert,or_assoc]) sep).symm
  · rw [signed_join,hd.2.2,he.2.2]
    exact (partition_map (signedPair c v) _ _ _ (fun i ↦ Finset.mem_insert)
      (fun i hi hm ↦ sep i hi (.inl hm))).symm

theorem assemble (c v : ι → ℝ) (l : Multiset (Bool × ℝ))
    (hl : l.card = (Finset.univ.filter fun i ↦ c i = 0).card)
    (h : ∀ a, 0 < a → (∃ i, |c i| = a) → ∃ d, RealizesFibre c v a d) :
    ∃ d : RealFineSupport, d.lines = l ∧ d.compact = Finset.univ.val.map c ∧
      d.signedBlocks = (Finset.univ.filter fun i ↦ c i ≠ 0).val.map (signedPair c v) := by
  let P := (Finset.univ.image fun i ↦ |c i|).filter (0 < ·)
  have aux (B : Finset ℝ) (hB : B ⊆ P) : ∃ d, RealizesLevels c v B l d := by
    induction B using Finset.induction_on with
    | empty =>
      refine ⟨lineCartan l,rfl,?_,?_⟩
      · simp [compact,lineCartan,hl]
        exact (constant_profile c 0).symm
      · simp [signedBlocks,lineCartan]
    | @insert a B hn ih =>
      obtain ⟨hm,ha⟩ := Finset.mem_filter.mp (hB (Finset.mem_insert_self _ _))
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
      obtain ⟨d,hd⟩ := h a ha ⟨i,hi⟩
      obtain ⟨e,he⟩ := ih ((Finset.subset_insert a B).trans hB)
      exact insert_level ha hn hd he
  obtain ⟨d,hd,hc,hv⟩ := aux P (by exact fun _ h ↦ h)
  have hP (i : ι) : |c i| ∈ P ↔ c i ≠ 0 :=
    ⟨fun hi ↦ abs_pos.mp (Finset.mem_filter.mp hi).2,
     fun hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,abs_pos.mpr hi⟩⟩
  refine ⟨d,hd,?_,?_⟩
  · have e : (Finset.univ.filter fun i ↦ |c i| ∈ P ∨ c i = 0) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ,true_and,hP,iff_true]
      exact ne_or_eq _ _
    rw [hc,e]
  · simpa only [hP] using hv

end ClassicalFPP.SectionFour.RealFineSupport
