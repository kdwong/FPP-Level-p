import ClassicalFPP.SectionEightAngularTrace

/-! The compact half-sums on the upper and lower rows of a component. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
namespace ClassicalFPP.SectionEight
open SectionFour
variable {n : ℕ} (S : Sites (Fin n)) (a : ℝ)
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "t₀" => contentLevelIndex (Sites.unitaryGrade S) a
local notation "b₀" => contentNegativeLevelIndex (Sites.unitaryGrade S) a
namespace Sites
variable (ha : 0 < a) (d : UnitaryBlockDatum (contentLevelIndexSet S.unitaryGrade a).card
    (contentLevelIndexSet S.unitaryGrade (-a)).card)
  (hd : d.IsValid) (δ : ℝ)
  (ht : ∀ i, (S.radius (contentLevelIndex S.unitaryGrade a i) : ℝ) / 2 =
    unitaryTopSite d.lowestWeight i + δ)
  (hb : ∀ j, (S.radius (contentNegativeLevelIndex S.unitaryGrade a j) : ℝ) / 2 =
    unitaryBottomSite d.lowestWeight j + δ)

include ha hd ht hb

theorem top_compact_trace (i : Fin p₀) :
    (S.orientation ((t₀) i) : ℂ) * S.fineCompactTrace ((t₀) i) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ d.topBlock j = d.topBlock i), compactEntry i j := by
  have hh := (S.component_centres a ha d δ hd ht hb).1
  have hs (j) : S.signedContent ((t₀) j) = S.content ((t₀) j) := by
    simp [signedContent,orientation,(S.top_positive a ha j).le]
  refine S.row_compact_trace (t₀) d.topBlock i (t₀).injective ?_ ?_ ?_
  · intro j
    rw [hs,hs,hh,hh,sub_left_inj]
    exact hd.2.1.injective.eq_iff
  · intro u hu
    apply (S.top_level a u).mpr
    change contentChainGrading S.signedContent (S.signedContent u) = _
    rw [hu]
    exact contentLevelIndex_level _ _ i
  intro j
  rw [orientation,if_pos (S.top_positive a ha i).le,Complex.ofReal_one,one_mul]
  exact compactEntry_order (t₀).strictMono i j

theorem bottom_compact_trace (i : Fin q₀) :
    (S.orientation ((b₀) i) : ℂ) * S.fineCompactTrace ((b₀) i) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ d.bottomBlock j = d.bottomBlock i), compactEntry i j := by
  have hh := (S.component_centres a ha d δ hd ht hb).2
  have hs (j) : S.signedContent ((b₀) j) = -S.content ((b₀) j) := by
    simp [signedContent,orientation,(S.bottom_negative a ha j).not_ge]
  have hanti : StrictAnti (b₀) := by
    intro j k h
    exact (contentLevelIndex S.unitaryGrade (-a)).strictMono (Fin.rev_lt_rev.mpr h)
  refine S.row_compact_trace (b₀) d.bottomBlock i hanti.injective ?_ ?_ ?_
  · intro j
    rw [hs,hs,neg_inj,hh,hh,sub_left_inj]
    exact hd.2.1.injective.eq_iff
  · intro u hu
    apply (S.bottom_level a u).mpr
    change contentChainGrading S.signedContent (S.signedContent u) = _
    rw [hu]
    exact contentNegativeLevelIndex_level _ _ i
  intro j
  rw [orientation,if_neg (S.bottom_negative a ha i).not_ge,Complex.ofReal_neg,
    Complex.ofReal_one,neg_one_mul,compactEntry_reverse hanti,neg_neg]

end Sites

end ClassicalFPP.SectionEight
