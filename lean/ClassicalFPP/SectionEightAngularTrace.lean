import ClassicalFPP.SectionEightFineCompactTrace
import ClassicalFPP.SectionEightUnitaryCentres

/-! The equal-content compact sum in the order of a single block. -/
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

/-- The signed compact half-sum on a fibre is computed in the order
of the chosen row. On the lower row both signs are reversed. -/
theorem row_compact_trace {r m : ℕ} (f : Fin r → Fin n)
    (l : Fin r → Fin m) (i : Fin r)
    (hf : Function.Injective f)
    (hc : ∀ j, S.signedContent (f j) = S.signedContent (f i) ↔ l j = l i)
    (hg : ∀ u, S.signedContent u = S.signedContent (f i) → u ∈ Set.range f)
    (ho : ∀ j, (S.orientation (f i) : ℂ) * compactEntry (f i) (f j) = compactEntry i j) :
    (S.orientation (f i) : ℂ) * S.fineCompactTrace (f i) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ l j = l i), compactEntry i j := by
  let t := Finset.univ.filter (fun j ↦ l j = l i)
  have he : Finset.univ.filter (fun u ↦ S.signedContent u = S.signedContent (f i)) =
      t.image f := by
    ext u
    simp only [t,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · intro h
      obtain ⟨j,rfl⟩ := hg u h
      exact ⟨j,(hc j).mp h,rfl⟩
    rintro ⟨j,h,rfl⟩
    exact (hc j).mpr h
  rw [fineCompactTrace,← Finset.sum_filter,he,Finset.sum_image hf.injOn,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ ↦ ho j)

theorem ordered_compact_sum {r : ℕ} (s : Finset (Fin n)) (h : s.card = r) (i : Fin r) :
    (∑ j ∈ s, compactEntry (s.orderEmbOfFin h i) j) = (r : ℂ) - 1 - 2 * i.val := by
  let e := s.orderEmbOfFin h
  have hs : Finset.univ.image e = s := by
    ext j
    rw [Finset.mem_image]
    simp only [Finset.mem_univ,true_and]
    change j ∈ Set.range (s.orderEmbOfFin h) ↔ _
    rw [Finset.range_orderEmbOfFin]
    rfl
  have he : (∑ j ∈ s, compactEntry (e i) j) = ∑ j, compactEntry i j := by
    calc
      _ = ∑ j ∈ Finset.univ.image e, compactEntry (e i) j := by rw [hs]
      _ = _ := by rw [Finset.sum_image e.injective.injOn]; simp only [compactEntry_order e.strictMono]
  exact he.trans ((difference_sum (Pi.basisFun ℂ (Fin r)) i).symm.trans
    (difference_count (Pi.basisFun ℂ (Fin r)) i))

end Sites

end ClassicalFPP.SectionEight
