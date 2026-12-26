import ClassicalFPP.SectionSixRetainedDatum
import ClassicalFPP.SectionSixPositiveChains

/-! The whole retained Cartan, including zero contents and repeated degrees. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP.SectionSix

variable {a b u s ε δ : ℕ} {α : Weight a} {β : Weight b}

def tailCoordinates (hu : u ≤ a) (hs : s ≤ b) :
    FullIndex u s ε δ ↪ FullIndex a b ε δ where
  toFun := Sum.map (Sum.map (tailIndex hu) (tailIndex hs)) id
  inj' := by
    have inj {p q : ℕ} (hp : p ≤ q) : Function.Injective (tailIndex hp) := by
      intro i j hij
      apply Fin.ext
      have h := congrArg Fin.val hij
      change q - p + i.val = q - p + j.val at h
      omega
    exact (Function.Injective.sumMap ((inj hu).sumMap (inj hs)) Function.injective_id)

/-- The contents along the two retained compact tails, together with the
additional real Cartan coordinate precisely in odd--odd signature. -/
def retainedContents (α : Weight a) (β : Weight b) (ε δ : ℕ) :
    FullIndex (zeroLength α) (retainedRank β (zeroLength α) ε δ) ε δ → ℝ :=
  integralContents α β ε δ ∘ tailCoordinates (SectionFive.zeroLength_le α)
    (retained_le β (zeroLength α) ε δ)

theorem retained_of_zero (hα : Antitone α) (hβ : Antitone β)
    (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
    (i : FullIndex a b ε δ) (hi : integralContents α β ε δ i = 0) :
    i ∈ Set.range (tailCoordinates (ε := ε) (δ := δ) (SectionFive.zeroLength_le α)
      (retained_le β (zeroLength α) ε δ)) := by
  rcases i with (i | i) | z
  · change rowContent α β ε δ 0 i = 0 at hi
    rw [rowContent, sub_zero] at hi
    have hcut := (Multiset.mem_filter.mp (zero_content_retained hα hβ hdim
      (site_mem_sites α β i) hi)).2
    change site α ε i < 2 * zeroLength α + ε at hcut
    have ht : a - zeroLength α ≤ i.val := by unfold site at hcut; omega
    refine ⟨.inl (.inl ⟨i.val - (a - zeroLength α), by change _ < zeroLength α; omega⟩), ?_⟩
    apply congrArg Sum.inl
    apply congrArg Sum.inl
    apply Fin.ext
    change a - zeroLength α + (i.val - (a - zeroLength α)) = i.val
    omega
  · change rowContent β α δ ε 0 i = 0 at hi
    rw [rowContent_swap, sub_zero] at hi
    have hsite : site β δ i ∈ sites α β ε δ := by
      rw [sites_swap β α]
      exact site_mem_sites β α i
    have hcut := (Multiset.mem_filter.mp (zero_content_retained hα hβ hdim hsite hi)).2
    have ht := (retained_iff_tail (u := zeroLength α) (ε := ε) (δ := δ) hβ i).mp hcut
    let s := retainedRank β (zeroLength α) ε δ
    refine ⟨.inl (.inr ⟨i.val - (b - s), by unfold s; omega⟩), ?_⟩
    apply congrArg Sum.inl
    apply congrArg Sum.inr
    apply Fin.ext
    change b - s + (i.val - (b - s)) = i.val
    unfold s
    omega
  exact ⟨.inr z, rfl⟩

namespace IntegralDatum
variable (R : IntegralDatum)

/-- A real line contributes one coordinate, a plane two and the trivial
orthogonal factor contributes one for each compact rotation. -/
abbrev Index := Fin R.f ⊕ ((Fin R.r ⊕ Fin R.r) ⊕ Fin (R.d / 2))

def contents : R.Index → ℝ :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (Sum.elim R.center R.center)
    (fun j ↦ fixedCoordinate (R.d % 2) j.val))

/-- The infinitesimal character in the orthogonal dictionary. A sign is
allowed on each real line. The order in a plane is fixed by its two labels. -/
structure Character (v : R.Index → ℝ) : Prop where
  line : ∀ i, |v (.inl i)| = R.x i
  upper : ∀ i, v (.inr (.inl (.inl i))) = R.center i + R.y i
  lower : ∀ i, v (.inr (.inl (.inr i))) = R.center i - R.y i
  fixed : ∀ j, v (.inr (.inr j)) = fixedCoordinate (R.d % 2) j.val

variable {R} {I : Type*} {c v : I → ℝ} (e : R.Index ↪ I)

/-- The two plane coordinates and every fixed coordinate are indexed with
multiplicities, including the possible fixed zero of the type D string. -/
theorem Character.inCoordinates (hc : ∀ i, c (e i) = R.contents i)
    (hv : R.Character (v ∘ e)) (hn : ∀ i, 0 ≤ c i)
    (hz : ∀ i, c i = 0 → i ∈ Set.range e) : R.InCoordinates c v := by
  constructor
  · exact hn
  · intro i hi
    obtain ⟨j, rfl⟩ := hz i hi
    rw [hc] at hi
    rcases j with j | ((j | j) | j)
    · exact .inr ⟨j, hv.line j⟩
    · exact ((R.center_bounds j).1.ne' hi).elim
    · exact ((R.center_bounds j).1.ne' hi).elim
    exact .inl ((hv.fixed j).trans hi)
  · intro j
    refine ⟨e (.inr (.inr j)), ?_⟩
    change |(v ∘ e) (.inr (.inr j))| = _
    rw [hv.fixed, abs_of_nonneg]
    unfold fixedCoordinate
    positivity
  · exact ⟨⟨fun i ↦ e (.inl i), fun _ _ h ↦ Sum.inl.inj (e.injective h)⟩,
      fun i ↦ ⟨hc (.inl i), hv.line i⟩⟩
  exact fun a ↦ ⟨_, hc (.inr (.inl (.inl a))), hv.upper a⟩

theorem Character.splitZero {v : R.Index → ℝ} (hv : R.Character v)
    (h : R.d = 0 → R.c % 2 = 1 → ∃ i, v i = 0) : R.SplitZero := by
  intro hd hc
  have hr := R.no_planes_of_split hd
  obtain ⟨i, hi⟩ := h hd hc
  rcases i with i | ((i | i) | i)
  · exact ⟨i, by rw [← hv.line, hi, abs_zero]⟩
  all_goals have := i.isLt; omega

end IntegralDatum

theorem retained_inCoordinates (hα : Antitone α) (hβ : Antitone β)
    (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
    {R : IntegralDatum} {v : FullIndex a b ε δ → ℝ}
    (e : R.Index ≃ FullIndex (zeroLength α) (retainedRank β (zeroLength α) ε δ) ε δ)
    (he : ∀ i, retainedContents α β ε δ (e i) = R.contents i)
    (hv : R.Character (v ∘ tailCoordinates (SectionFive.zeroLength_le α)
      (retained_le β (zeroLength α) ε δ) ∘ e)) :
    R.InCoordinates (integralContents α β ε δ) v := by
  let ι := tailCoordinates (ε := ε) (δ := δ) (SectionFive.zeroLength_le α)
    (retained_le β (zeroLength α) ε δ)
  apply IntegralDatum.Character.inCoordinates (e.toEmbedding.trans ι) he hv
  · rintro ((i | i) | z)
    · exact le_max_left _ _
    · exact le_max_left _ _
    exact le_rfl
  intro i hi
  obtain ⟨j, rfl⟩ := retained_of_zero hα hβ hdim i hi
  exact ⟨e.symm j, congrArg ι (e.apply_symm_apply j)⟩

end ClassicalFPP.SectionSix
