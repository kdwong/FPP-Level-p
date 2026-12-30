import ClassicalFPP.SectionEightMoving
import ClassicalFPP.SectionSixMovingLines

/-! The two outcomes of spectral separation for quaternionic orthogonal groups. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight
open SectionSix.IntegralDatum
variable {I : Type} {r d : ℕ} {x : Fin r → ℝ} {c v : I → ℝ} {t ℓ h : ℝ}

/-- The signed coordinates on the original Cartan, after folding, and
the absolute infinitesimal character on the residual factor. The inclusion
retains multiplicities. It also allows an empty interval or a single zero. -/
structure ResidualCoordinates (c v : I → ℝ) (x : Fin r → ℝ) (d : ℕ) (t : ℝ) where
  parity : d ≤ 1
  twist : |t| ≤ 1/2
  short : r = 0 → t = 0
  nonnegative : ∀ i, 0 ≤ x i
  content : ∀ i, 0 ≤ c i
  incl : Fin r ⊕ (Fin r ⊕ Fin d) ↪ I
  absolute (j) : |v (incl j)| = entry x d t j
  zero (i : I) : c i = 0 → i ∈ Set.range incl

namespace ResidualCoordinates
variable (R : ResidualCoordinates c v x d t)

theorem restricted_gap (gap : AbsoluteSpectralGap (Set.range fun i ↦ |v i|) ℓ h)
    (hh : ∃ j, h ≤ |v (R.incl j)|) :
    ∃ S, Moving x d t S := by
  let J := Finset.univ.filter fun j ↦ h ≤ entry x d t j
  have hm : J.Nonempty := by
    obtain ⟨j,hj⟩ := hh
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [← R.absolute]⟩⟩
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image J (entry x d t) hm
  have hle := (Finset.mem_filter.mp hj).2
  have hsep (a) (ha : Spectrum x (d : ℝ) t a) : a ≤ ℓ ∨ entry x d t j ≤ a := by
    obtain ⟨k,rfl⟩ := (entry_range R.parity a).mpr ha
    have hg := gap.separates _ (Set.mem_range_self (f := fun i ↦ |v i|) (R.incl k))
    rw [R.absolute] at hg
    exact hg.imp_right fun hk ↦ hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)
  exact ⟨_,moving_of_gap R.nonnegative (by exact_mod_cast R.parity) R.twist gap.nonneg
    (by linarith [gap.width] : 1 < entry x d t j - ℓ)
    ((entry_range R.parity _).mp (Set.mem_range_self _)) hsep⟩

theorem ordinary (gap : AbsoluteSpectralGap (Set.range fun i ↦ |v i|) ℓ h)
    (un : (∀ j, |v (R.incl j)| ≤ ℓ) → PositiveBounds c v ℓ h) :
    Separated c v ∨ ∃ S, Moving x d t S := by
  by_cases he : ∃ j, h ≤ |v (R.incl j)|
  · exact .inr (R.restricted_gap gap he)
  have low (j) : |v (R.incl j)| ≤ ℓ :=
    (gap.separates _ (Set.mem_range_self (f := fun i ↦ |v i|) (R.incl j))).resolve_right
      (fun hj ↦ he ⟨j,hj⟩)
  have hb := un low
  have hh : 0 < h := by linarith [gap.width,gap.nonneg]
  have small (i) (hi : c i < h) : |v i| ≤ ℓ := by
    rcases (R.content i).eq_or_lt with h₀ | hp
    · obtain ⟨j,rfl⟩ := R.zero i h₀.symm
      exact low j
    exact (hb i hp).2 hi
  obtain ⟨i,hi⟩ := gap.upper_mem
  change |v i| = h at hi
  have hg : h ≤ c i := by
    by_contra! hm
    linarith [small i hm,gap.width]
  exact .inl ⟨h,h,ℓ,hh,gap.nonneg,by linarith [gap.width],⟨i,hg⟩,
    fun i hci ↦ (hb i (hh.trans_le hci)).1 hci,small⟩

include R in
theorem terminal (ht : ∀ i j, i ≠ j → 1 < |v i| + |v j|) :
    Terminal x d t := by
  have hs (i j) (hij : i ≠ j) : 1 < entry x d t i + entry x d t j := by
    rw [← R.absolute,← R.absolute]
    exact ht _ _ (R.incl.injective.ne hij)
  refine ⟨fun i ↦ hs (.inl i) (.inr (.inl i)) (by simp),fun i j hij ↦
    hs (.inr (.inl i)) (.inr (.inl j)) (by simp [hij]),fun i hd ↦ ?_⟩
  have h₁ : d = 1 := by exact_mod_cast hd
  exact hs (.inr (.inl i)) (.inr (.inr ⟨0,by omega⟩)) (by simp)

/-- A gap in type D either gives an upper segment in the good range or
violates the residual character bound. A terminal violation uses the
unitary step bound only in the absence of a residual factor. -/
theorem alternatives [Fintype I] [Nonempty I] (out : Violation 0 v)
    (un : ∀ ℓ h, AbsoluteSpectralGap (Set.range fun i ↦ |v i|) ℓ h →
      (∀ j, |v (R.incl j)| ≤ ℓ) → PositiveBounds c v ℓ h)
    (steps : (∀ i, 0 < c i) → r = 0 → UnitSteps v) :
    Separated c v ∨ ∃ S, Moving x d t S := by
  rcases out with ⟨ℓ,h,gap⟩ | ⟨hd,_⟩ | ⟨_,hn,ht⟩
  · exact R.ordinary gap (un ℓ h gap)
  · norm_num at hd
  by_cases hr : r = 0
  · have hc (i) : 0 < c i := by
      refine (R.content i).lt_of_ne fun h ↦ ?_
      obtain ⟨j | j | j,rfl⟩ := R.zero i h.symm
      · have := j.isLt; omega
      · have := j.isLt; omega
      apply hn (R.incl (.inr (.inr j)))
      apply abs_eq_zero.mp
      rw [R.absolute,entry,R.short hr,abs_zero]
    exact .inl (separated_of_positive hc ((steps hc hr).positive hn ht))
  have : Nonempty (Fin r) := ⟨⟨0,by omega⟩⟩
  have hd : (d : ℝ) = 0 ∨ (d : ℝ) = 1 := by
    have := R.parity
    exact_mod_cast (show d = 0 ∨ d = 1 by omega)
  exact .inr ⟨_,moving_of_terminal hd (R.terminal ht)⟩

end ResidualCoordinates
end ClassicalFPP.SectionEight
