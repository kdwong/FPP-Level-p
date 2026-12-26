import ClassicalFPP.SectionFiveQuaternionicSpectrum
import ClassicalFPP.SectionFiveQuaternionicContentOrder
import ClassicalFPP.SectionFourFineCoordinates

/-! The two compact rows and the split differential on a maximally split Cartan. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 750000

namespace ClassicalFPP.SectionFive

/-- A pair (c,x) accounts for one axis in each row. Unpaired axes of
the same content cannot remain in both rows. -/
structure CartanData where
  upper : Multiset ℝ
  lower : Multiset ℝ
  pairs : Multiset (ℝ × ℝ)
  disjoint : ∀ y ∈ upper, y ∉ lower
  dominant : ∀ z ∈ pairs, 0 ≤ z.2

namespace CartanData
variable (f : CartanData)

def top := f.upper + f.pairs.map Prod.fst
def bottom := f.lower + f.pairs.map Prod.fst
def cartan := (f.upper + f.lower).map (fun y ↦ (y, (0 : ℝ))) + f.pairs +
  f.pairs.map (fun z ↦ (z.1, -z.2))

def Rows {p q : ℕ} (c : Fin p ⊕ Fin q → ℝ) : Prop :=
  f.top = Finset.univ.val.map (c ∘ Sum.inl) ∧ f.bottom = Finset.univ.val.map (c ∘ Sum.inr)

def Spectrum {ι : Type} [Fintype ι] (c v : ι → ℝ) : Prop :=
  f.cartan = Finset.univ.val.map (fun i ↦ (c i, v i - c i))

def Window (ℓ h : ℝ) : Prop :=
  0 ≤ ℓ ∧ ℓ + 1 < h ∧ ∀ z ∈ f.cartan, |z.1 + z.2| ≤ ℓ ∨ h ≤ |z.1 + z.2|

/-- The two boundary estimates, under the sole condition on small centres. -/
def Boundary (ℓ h : ℝ) : Prop :=
  (∀ z ∈ f.pairs, z.1 ≤ 1 → z.1 ≤ ℓ) → ∀ z ∈ f.pairs,
    (1 < z.1 → z.1 < h → z.1 + z.2 ≤ ℓ) ∧ (h ≤ z.1 → h ≤ z.1 - z.2)

def SmallCrossing (h : ℝ) := ∃ z ∈ f.pairs, z.1 ≤ 1 ∧ h ≤ z.1 + z.2

/-- An initial set of contents includes all repeated occurrences. -/
def restrict (S : Set ℝ) : CartanData where
  upper := f.upper.filter (· ∈ S)
  lower := f.lower.filter (· ∈ S)
  pairs := f.pairs.filter (·.1 ∈ S)
  disjoint _ hx hy := f.disjoint _ (Multiset.mem_filter.mp hx).1 (Multiset.mem_filter.mp hy).1
  dominant _ hx := f.dominant _ (Multiset.mem_filter.mp hx).1

def orient (swap : Bool) : CartanData :=
  if swap then ⟨f.lower, f.upper, f.pairs, fun y hy hx ↦ f.disjoint y hx hy, f.dominant⟩ else f

@[simp] theorem orient_pairs (b) : (f.orient b).pairs = f.pairs := by cases b <;> rfl

theorem restrict_rows (S : Set ℝ) :
    (f.restrict S).top = f.top.filter (· ∈ S) ∧
    (f.restrict S).bottom = f.bottom.filter (· ∈ S) := by
  simp [restrict, top, bottom, Multiset.filter_map]

theorem mem_cartan {z} (hz : z ∈ f.pairs) :
    z ∈ f.cartan ∧ (z.1, -z.2) ∈ f.cartan :=
  ⟨Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr hz))),
    Multiset.mem_add.mpr (.inr (Multiset.mem_map.mpr ⟨_, hz, rfl⟩))⟩

variable {f} {ι : Type} [Fintype ι] {c v : ι → ℝ} {ℓ h : ℝ}
  (spec : f.Spectrum c v) (gap : AbsoluteSpectralGap (Set.range fun i ↦ |v i|) ℓ h)

include spec in
theorem Spectrum.mem {z} (hz : z ∈ f.cartan) :
    |z.1 + z.2| ∈ Set.range (fun i ↦ |v i|) := by
  rw [show f.cartan = _ from spec] at hz
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
  exact ⟨i, by simp⟩

include spec gap in
theorem Spectrum.avoids : f.Window ℓ h :=
  ⟨gap.nonneg, gap.width, fun _ hz ↦ gap.separates _ (spec.mem hz)⟩

include spec gap in
theorem Spectrum.small_crossing (pos : ∀ i, 0 < c i) (bound : f.Boundary ℓ h)
    (cut : ¬∀ i, (h ≤ c i → h ≤ v i) ∧ (c i < h → |v i| ≤ ℓ)) : f.SmallCrossing h := by
  by_contra hn
  have low (z) (hz : z ∈ f.pairs) (hs : z.1 ≤ 1) : z.1 + z.2 ≤ ℓ := by
    have hpos : 0 < z.1 := by
      have hz' := (f.mem_cartan hz).1
      rw [show f.cartan = _ from spec] at hz'
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz'
      exact pos i
    have ht := gap.separates _ (spec.mem (f.mem_cartan hz).1)
    rw [abs_of_pos (add_pos_of_pos_of_nonneg hpos (f.dominant _ hz))] at ht
    exact ht.resolve_right fun hh ↦ hn ⟨z, hz, hs, hh⟩
  have b := bound (fun z hz hs ↦ by linarith [low z hz hs, f.dominant z hz])
  apply cut
  intro i
  have hi : (c i, v i - c i) ∈ f.cartan := by
    rw [show f.cartan = _ from spec]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
  have hp (z) (hz : z ∈ f.pairs) (hc : z.1 = c i)
      (he : z.2 = v i - c i ∨ -z.2 = v i - c i) :
      (h ≤ c i → h ≤ v i) ∧ (c i < h → |v i| ≤ ℓ) := by
    have hx := f.dominant z hz
    constructor
    · intro hhi
      have := (b z hz).2 (hc ▸ hhi)
      rcases he with he | he <;> linarith
    intro hlo
    have hu := (le_or_gt z.1 1).elim (low z hz) (fun hl ↦ (b z hz).1 hl (hc ▸ hlo))
    rcases he with he | he <;> apply abs_le.mpr <;> constructor <;> linarith [pos i]
  rcases Multiset.mem_add.mp hi with h₁ | h₂
  · rcases Multiset.mem_add.mp h₁ with h₀ | h₁
    · obtain ⟨_, _, he⟩ := Multiset.mem_map.mp h₀
      have e : v i = c i := sub_eq_zero.mp (congrArg Prod.snd he).symm
      rw [e, abs_of_pos (pos i)]
      have hv := gap.separates _ (Set.mem_range_self (f := fun j ↦ |v j|) i)
      rw [e, abs_of_pos (pos i)] at hv
      exact ⟨id, fun lt ↦ hv.resolve_right lt.not_ge⟩
    exact hp _ h₁ rfl (.inl rfl)
  obtain ⟨z, hz, he⟩ := Multiset.mem_map.mp h₂
  exact hp z hz (congrArg Prod.fst he) (.inr (congrArg Prod.snd he))

end CartanData

section Retained
open private ClassicalFPP.SectionFour.RealFineSupport.lift_labels from ClassicalFPP.SectionFourFineCoordinates

def fixedCoordinates (m : ℕ) := Finset.univ.val.map (fun i : Fin m ↦ (i.val : ℝ) + 1)

def CartanData.Lines {s : ℕ} (f : CartanData) (k : Weight s) (m : ℕ) (x : Fin s → ℝ) : Prop :=
  f.lower = 0 ∧ f.upper = fixedCoordinates m ∧
  f.pairs = Finset.univ.val.map (fun i ↦ (((k i : ℝ) + 1) / 2, x i))

private theorem lines_of_rows {s m : ℕ} {k : Weight s} (f : CartanData)
    (ht : f.top = f.bottom + fixedCoordinates m)
    (hb : f.bottom = Finset.univ.val.map (fun i ↦ ((k i : ℝ) + 1) / 2)) :
    ∃ x, f.Lines k m x := by
  have eq : f.upper = f.lower + fixedCoordinates m := by
    unfold CartanData.top CartanData.bottom at ht
    rw [add_right_comm f.lower] at ht
    exact add_right_cancel ht
  have hz : f.lower = 0 := by
    by_contra hn
    obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hn
    exact f.disjoint y (by rw [eq]; exact Multiset.mem_add.mpr (.inl hy)) hy
  simp only [CartanData.bottom, hz, zero_add] at hb eq
  obtain ⟨x, hx⟩ := ClassicalFPP.SectionFour.RealFineSupport.lift_labels _ _ _ hb
  exact ⟨x, hz, eq, hx⟩

private theorem positions_partition {n s m : ℕ} (r : Fin s → ℕ)
    (hr : StrictMono r) (h : ∀ i, r i ∈ Finset.Icc 1 n)
    (E : Fin m ≃o ↥(Finset.Icc 1 n \ Finset.univ.image r)) :
    Finset.univ.val.map (fun i : Fin n ↦ i.val + 1) =
      Finset.univ.val.map r + Finset.univ.val.map (fun i ↦ (E i).val) := by
  let U := Finset.Icc 1 n
  let T := Finset.univ.image r
  have sub : T ⊆ U := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact h i
  have all : Finset.univ.val.map (fun i : Fin n ↦ i.val + 1) = U.val := by
    rw [← Finset.image_val_of_injOn (show Set.InjOn (fun i : Fin n ↦ i.val + 1)
      (Finset.univ : Finset (Fin n)) from fun _ _ _ _ he ↦ Fin.ext (Nat.add_right_cancel he))]
    congr 1
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, U, Finset.mem_Icc]
    exact ⟨by rintro ⟨i, rfl⟩; omega, fun hj ↦ ⟨⟨j-1, by omega⟩, by dsimp; omega⟩⟩
  have rest : Finset.univ.val.map (fun i ↦ (E i).val) = (U \ T).val := by
    change Finset.univ.val.map (Subtype.val ∘ E.toEquiv) = _
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
    rw [Finset.univ_eq_attach]
    exact Multiset.attach_map_val (U \ T).val
  rw [all, rest, ← Finset.image_val_of_injOn (hr.injective.injOn), add_comm, Finset.sdiff_val]
  exact (tsub_add_cancel_of_le (Finset.val_le_iff.mpr sub)).symm

variable {p q : ℕ} {α : Weight p} {β : Weight q}
  (hα : Antitone α) (hβ : Antitone β) (hab : zeroLength β ≤ zeroLength α)
local notation "a" => zeroLength α
local notation "b" => zeroLength β
local notation "s" => retainedRank β (a)
local notation "m" => (a) - (s)
local notation "hs" => (retainedRank_bounds hβ hab).2.2
local notation "hb" => (retainedRank_bounds hβ hab).1
local notation "lam" => tailWeight β (hs)
local notation "ρ" => content (sites α β)

/-- The initial interval preceding every exterior content. -/
def retainedSet (α : Weight p) (β : Weight q) : Set ℝ :=
  {x | ∀ j ∈ prefixSites α (zeroLength α) + prefixSites β (retainedRank β (zeroLength α)),
    x < content (sites α β) j}

theorem retainedSet_lower (α : Weight p) (β : Weight q) : IsLowerSet (retainedSet α β) :=
  fun _ _ le hy j hj ↦ le.trans_lt (hy j hj)

include hα hβ hab

theorem small_mem_retainedSet {x : ℝ} (hx : x ≤ 1) : x ∈ retainedSet α β :=
  fun _ hj ↦ hx.trans_lt (original_exterior_content_gt_one hα hβ hab hj)

theorem mem_retainedSet {y : ℕ} (hy : y ∈ sites α β) :
    ρ y ∈ retainedSet α β ↔ y ≤ 2 * (a) + 1 :=
  ⟨fun h ↦ le_of_not_gt fun gt ↦ lt_irrefl _ (h _ (original_high_site_mem_exterior hα hβ hab hy gt)),
    fun hc _ hj ↦ original_retained_content_lt hα hβ hab hy hc hj⟩

private theorem tail_contents :
    (tailSites (a)).map ρ = (rowSites (lam)).map ρ + fixedCoordinates (m) := by
  let r := fun i : Fin ((s) - (b)) ↦ i.val + 1 + β (positiveIndex (hs) (hb) i) / 2
  let z (j : ℕ) := 2 * (b) + 2 * j
  have hr (i) : r i ∈ Finset.Icc 1 ((a) - (b)) :=
    Finset.mem_Icc.mpr ⟨by dsimp [r]; omega, positive_positions_bound β (hs) (hb)
      (fun j hj ↦ (retained_iff_tail hβ (a) j).mpr hj) i⟩
  have hz (j) (hj : j ∈ Finset.Icc 1 ((a) - (b))) : z j ∈ sites α β := by
    apply Multiset.mem_add.mpr
    left
    rw [rowSites_split α (zeroLength_le α), zero_tailWeight hα, zero_rowSites]
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj
    refine Multiset.mem_add.mpr (.inr (Multiset.mem_map.mpr
      ⟨⟨(b) + j - 1, by omega⟩, Finset.mem_val.mpr (Finset.mem_univ _), ?_⟩))
    dsimp [z]
    omega
  have hl : rowSites (lam) = positiveSites β (hs) (hb) + tailSites (b) := by
    have he := rowSites_positive_split β (hs) (hb)
    rw [rowSites_split β (hs), zero_tailWeight hβ, zero_rowSites, add_assoc] at he
    exact add_left_cancel he
  obtain ⟨pair, E, he⟩ := original_residual_contents hα hβ hab
  have hpart := positions_partition r (positive_positions_strictMono hβ (hs) (hb)) hr E
  have eq : tailSites (a) = tailSites (b) +
      ((Finset.univ.val.map r + Finset.univ.val.map (fun i ↦ (E i).val)).map z) := by
    rw [← hpart, Multiset.map_map]
    exact tailSites_split hab
  have paired : (Finset.univ.val.map r).map (ρ ∘ z) = (positiveSites β (hs) (hb)).map ρ := by
    rw [Multiset.map_map, positiveSites, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ ↦ ?_
    change ρ (z (r i)) = ρ (site β (positiveIndex (hs) (hb) i))
    have hm : site β (positiveIndex (hs) (hb) i) ∈ sites α β :=
      Multiset.mem_add.mpr (.inr (Multiset.mem_map.mpr ⟨_, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩))
    rw [← splitContent_eq_content hα hβ (hz _ (hr i)), ← splitContent_eq_content hα hβ hm,
      (positive_site_parameters β (hs) (hb)).1]
    simpa only [Nat.add_zero, z, r] using (pair i 0 (Nat.zero_le _)).trans (pair i _ le_rfl).symm
  have fixed : (Finset.univ.val.map (fun i ↦ (E i).val)).map (ρ ∘ z) = fixedCoordinates (m) := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ ↦ ?_
    exact (splitContent_eq_content hα hβ (hz _ (Finset.mem_sdiff.mp (E i).property).1)).symm.trans
      (he i)
  rw [eq, hl, Multiset.map_add, Multiset.map_map, Multiset.map_add, paired, fixed, Multiset.map_add]
  ac_rfl

/-- All occurrences of a repeated content are retained together. Each
second-row coordinate determines a pair, including at zero weight. -/
theorem retained_lines {f : CartanData} (rows : f.Rows (quaternionicContentCoordinates α β)) :
    ∃ x, (f.restrict (retainedSet α β)).Lines (lam) (m) x := by
  let S := retainedSet α β
  have drop (B : Multiset ℕ) (h : ∀ y ∈ B, y ∈ prefixSites α (a) + prefixSites β (s)) :
      (B.map ρ).filter (· ∈ S) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    exact fun he ↦ lt_irrefl _ (he _ (h y hy))
  have ht : f.top = (rowSites α).map ρ := by
    rw [rows.1, rowSites, Multiset.map_map]; rfl
  have hl : f.bottom = (rowSites β).map ρ := by
    rw [rows.2, rowSites, Multiset.map_map]; rfl
  have top : (f.restrict S).top = (tailSites (a)).map ρ := by
    rw [(f.restrict_rows S).1, ht, rowSites_split α (zeroLength_le α), zero_tailWeight hα,
      zero_rowSites, Multiset.map_add, Multiset.filter_add,
      drop _ (fun _ h ↦ Multiset.mem_add.mpr (.inl h)), zero_add]
    refine Multiset.filter_eq_self.mpr ?_
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    have hm : y ∈ rowSites α := by
      rw [rowSites_split α (zeroLength_le α), zero_tailWeight hα, zero_rowSites]
      exact Multiset.mem_add.mpr (.inr hy)
    apply (mem_retainedSet hα hβ hab (Multiset.mem_add.mpr (.inl hm))).mpr
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hy
    omega
  have bot : (f.restrict S).bottom = (rowSites (lam)).map ρ := by
    rw [(f.restrict_rows S).2, hl, rowSites_split β (hs), Multiset.map_add, Multiset.filter_add,
      drop _ (fun _ h ↦ Multiset.mem_add.mpr (.inr h)), zero_add]
    apply Multiset.filter_eq_self.mpr
    intro x hx
    obtain ⟨_, hy, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hy
    rw [tailWeight_site]
    apply (mem_retainedSet hα hβ hab (Multiset.mem_add.mpr (.inr
      (Multiset.mem_map.mpr ⟨_, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩)))).mpr
    exact Nat.le_of_lt_succ ((retained_iff_tail hβ (a) _).mpr (Nat.le_add_right _ _))
  apply lines_of_rows
  · rw [top, bot, tail_contents hα hβ hab]
  rw [bot, rowSites, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ by
    rw [Function.comp_apply, tailWeight_site]
    exact retained_content hα hβ hab i

end Retained

namespace CartanData

variable {ι : Type} [Fintype ι] {c v : ι → ℝ} {ℓ h : ℝ}
  {s m : ℕ} {k : Weight s} {x : Fin s → ℝ} {f : CartanData}

/-- The moving set consists of exactly the lines reaching h. Its
members necessarily have degree zero or one. -/
theorem moving_lines {S : Set ℝ} {b : Bool} (small : ∀ z : ℝ, z ≤ 1 → z ∈ S)
    (lines : ((f.restrict S).orient b).Lines k m x)
    (bound : ∀ i, k i ≤ 2 * m + 1) (spec : f.Spectrum c v)
    (gap : AbsoluteSpectralGap (Set.range fun i ↦ |v i|) ℓ h)
    (ends : f.Boundary ℓ h) (hit : f.SmallCrossing h) :
    ∃ F : QuaternionicDeformationParameters s m k,
      F.exponentsAt 0 = x ∧ F.cutoff = ℓ ∧
      ∀ i, i ∈ F.moving ↔ h ≤ x i + ((k i : ℝ) + 1) / 2 := by
  let γ (i) := ((k i : ℝ) + 1) / 2
  have pairs := lines.2.2
  rw [orient_pairs] at pairs
  have mem (i) : (γ i, x i) ∈ f.pairs :=
    (Multiset.mem_filter.mp (show (γ i, x i) ∈ (f.restrict S).pairs by
      rw [pairs]; exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩)).1
  have hx (i) : 0 ≤ x i := f.dominant _ (mem i)
  have fixed (j : Fin m) : (j.val : ℝ) + 1 ∈ f.upper + f.lower := by
    have hj : (j.val : ℝ) + 1 ∈ ((f.restrict S).orient b).upper := by
      rw [lines.2.1]
      exact Multiset.mem_map.mpr ⟨j, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    cases b
    · exact Multiset.mem_add.mpr (.inl (Multiset.mem_filter.mp hj).1)
    · exact Multiset.mem_add.mpr (.inr (Multiset.mem_filter.mp hj).1)
  have gap₀ : AbsoluteSpectralGap (insert 0 (Set.range fun i ↦ |v i|)) ℓ h :=
    ⟨gap.nonneg, gap.width, .inr gap.upper_mem, by
      rintro y (rfl | hy)
      · exact .inl gap.nonneg
      exact gap.separates _ hy⟩
  have hm : (m : ℝ) ≤ ℓ := by
    apply fixed_string_bound gap₀
    rintro (_ | j) hj
    · exact .inl (by simp)
    have hs : ((j : ℝ) + 1, 0) ∈ f.cartan :=
      Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
        (Multiset.mem_map.mpr ⟨_, fixed ⟨j, hj⟩, rfl⟩))))
    exact .inr (by simpa [abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) + 1)] using spec.mem hs)
  let I := Finset.univ.filter fun i ↦ h ≤ x i + γ i
  have hi (i) : i ∈ I ↔ h ≤ x i + γ i := by simp [I]
  have ne : I.Nonempty := by
    obtain ⟨z, hz, hs, hh⟩ := hit
    have hz' : z ∈ (f.restrict S).pairs := Multiset.mem_filter.mpr ⟨hz, small _ hs⟩
    rw [pairs] at hz'
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz'
    exact ⟨i, (hi i).mpr (by rw [add_comm]; exact hh)⟩
  refine ⟨⟨x, I, ne, ℓ, hx, hm, ?_, ?_, ?_, ?_⟩, ?_, rfl, hi⟩
  · intro i hmoving
    by_contra! big
    have hb : (k i : ℝ) ≤ 2 * m + 1 := by exact_mod_cast bound i
    have h₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by have := bound i; omega)
    have hi' : (1 : ℝ) < k i := by exact_mod_cast big
    have low := (ends (fun _ _ hz ↦ hz.trans (h₁.trans hm)) _ (mem i)).1
      (by dsimp [γ]; linarith) (by dsimp [γ]; linarith [gap.width])
    change γ i + x i ≤ ℓ at low
    linarith [gap.width, (hi i).mp hmoving]
  · intro i hout
    have hz := gap.separates _ (spec.mem (f.mem_cartan (mem i)).1)
    change |γ i + x i| ≤ ℓ ∨ h ≤ |γ i + x i| at hz
    rw [add_comm, abs_of_nonneg (add_nonneg (hx i) (by dsimp [γ]; positivity))] at hz
    exact hz.resolve_right (mt (hi i).mpr hout)
  · intro i hin eq
    have h₁ := (hi i).mp hin
    have h₂ : |γ i - x i| ∈ Set.range (fun j ↦ |v j|) := spec.mem (f.mem_cartan (mem i)).2
    rw [abs_sub_comm] at h₂
    simp only [γ, eq, Nat.cast_zero, zero_add] at h₁ h₂
    exact gap.quaternionic_weight_zero h₁ h₂
  · intro i hin eq
    have h₁ := (hi i).mp hin
    have h₂ : |γ i - x i| ∈ Set.range (fun j ↦ |v j|) := spec.mem (f.mem_cartan (mem i)).2
    rw [abs_sub_comm] at h₂
    norm_num [γ, eq] at h₁ h₂
    exact gap.quaternionic_weight_one h₁ h₂
  funext i
  simp [QuaternionicDeformationParameters.exponentsAt]

end CartanData
end ClassicalFPP.SectionFive
