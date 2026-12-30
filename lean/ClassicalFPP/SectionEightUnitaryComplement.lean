import ClassicalFPP.SectionEightUnitarySites
import ClassicalFPP.SectionEightTranslation
import ClassicalFPP.SectionFourContentLevelProductAxes
import ClassicalFPP.SectionFourSiteContentComplement

/-! Removing the complementary fibres subtracts the same number of earlier sites in every block. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 670000
namespace ClassicalFPP.SectionEight
open SectionFour
variable {n : ℕ} (S : Sites (Fin n)) (a : ℝ)
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "top₀" => contentLevelIndex (Sites.unitaryGrade S) a
local notation "bot₀" => contentNegativeLevelIndex (Sites.unitaryGrade S) a
namespace Sites

variable (ha : 0 < a)

local notation "z₀" => Finset.card (contentLocalComplementSet (Sites.unitaryGrade S) a)
local notation "axes₀" => Equiv.symm (contentLocalProductAxes (Sites.unitaryGrade S) a ha)
local notation "r₀" => (fun i ↦ (Sites.radius S i : ℝ) / 2)

def excludedSites : Multiset ℝ :=
  Finset.univ.val.map (fun j : Fin z₀ ↦ (r₀) ((axes₀) (.inr j)))

def earlierSites : ℕ :=
  (Finset.univ.filter (fun j : Fin z₀ ↦ |S.unitaryGrade ((axes₀) (.inr j))| < a)).card

theorem grade_mono {i j : Fin n} (h : (r₀) i ≤ (r₀) j) :
    |S.unitaryGrade i| ≤ |S.unitaryGrade j| := by
  rw [S.grade_abs,S.grade_abs]
  apply contentChainGrading_monotone
  apply S.content_mono
  exact_mod_cast (show (S.radius i : ℝ) ≤ S.radius j by dsimp at h; linarith)

theorem earlier_count (i : Fin n) (hi : |S.unitaryGrade i| = a) :
    (r₀) i ∉ S.excludedSites a ha ∧
    ((S.excludedSites a ha).filter (· < (r₀) i)).card = S.earlierSites a ha := by
  have hn := contentLocalProductAxes_complement S.unitaryGrade a ha
  constructor
  · intro hm
    obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp hm
    exact hn j ((le_antisymm (S.grade_mono hj.le) (S.grade_mono hj.symm.le)).trans hi)
  rw [excludedSites,Multiset.filter_map,Multiset.card_map]
  change (Finset.univ.filter (fun j : Fin z₀ ↦ (r₀) ((axes₀) (.inr j)) < (r₀) i)).card =
    (Finset.univ.filter (fun j : Fin z₀ ↦ |S.unitaryGrade ((axes₀) (.inr j))| < a)).card
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun h ↦ lt_of_le_of_ne ((S.grade_mono h.le).trans_eq hi) (hn j),
    fun h ↦ lt_of_not_ge fun hn' ↦ h.not_ge (hi.symm.trans_le (S.grade_mono hn'))⟩

variable (μ : UnitaryWeight (contentLevelIndexSet S.unitaryGrade a).card
    (contentLevelIndexSet S.unitaryGrade (-a)).card) (δ : ℝ)

theorem sites_decomposition
    (ht : ∀ i, (r₀) ((top₀) i) = unitaryTopSite μ i + δ)
    (hb : ∀ j, (r₀) ((bot₀) j) = unitaryBottomSite μ j + δ) :
    S.translatedSites 0 =
      (unitaryShiftedSites μ).map (fun y ↦ y + δ) + S.excludedSites a ha := by
  let e : (Fin p₀ ⊕ Fin q₀) ⊕ Fin z₀ ≃ Fin n :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin z₀))).trans (axes₀)
  have he : Finset.univ.val.map (fun i ↦ (r₀) (e i)) = Finset.univ.val.map (r₀) := by
    change Finset.univ.val.map ((r₀) ∘ e) = _
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  rw [multiset_map_univ_sum,multiset_map_univ_sum] at he
  simpa only [translatedSites, Int.cast_zero,zero_div,sub_zero,excludedSites,
    unitaryShiftedSites, Multiset.map_add,Multiset.map_map,Function.comp_def,
    e,Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,Sum.map_inr,
    Equiv.refl_apply, contentLocalProductAxes_top,contentLocalProductAxes_bottom,ht,hb]
    using he.symm

end Sites

end ClassicalFPP.SectionEight
