import ClassicalFPP.SectionEightAngularTrace
import AlgebraicFPP.UnitaryAngularWeight

/-! The row progressions determine the character before the noncompact shift. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
namespace ClassicalFPP.SectionEight
open SectionFour

variable {p q : ℕ} (d : UnitaryBlockDatum p q) (hd : d.IsValid)
include hd

theorem top_angular_site (i : Fin p) :
    (unitaryTopSite d.lowestWeight i : ℂ) -
        (∑ j ∈ Finset.univ.filter (fun j ↦ d.topBlock j = d.topBlock i), compactEntry i j) =
      (d.angularWeight (.inl i) : ℂ) + 2 * (d.rhoRadical (d.topBlock i) : ℂ) := by
  let k := d.topBlock i
  let s := Finset.univ.filter (fun j ↦ d.topBlock j = k)
  have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  let t := (s.orderIsoOfFin (hd.2.2.1 k)).symm ⟨i,hi⟩
  have he : s.orderEmbOfFin (hd.2.2.1 k) t = i :=
    congrArg Subtype.val ((s.orderIsoOfFin (hd.2.2.1 k)).apply_symm_apply ⟨i,hi⟩)
  have hv := unitaryDatum_top_progression d hd k t
  change unitaryTopSite d.lowestWeight (s.orderEmbOfFin (hd.2.2.1 k) t) = _ at hv
  have hw := Sites.ordered_compact_sum s (hd.2.2.1 k) t
  rw [he] at hv hw
  change (unitaryTopSite d.lowestWeight i : ℂ) - (∑ j ∈ s, compactEntry i j) =
    ((d.leviContent k + (d.block k).orientationOffset : ℝ) : ℂ) + 2 * (d.rhoRadical k : ℂ)
  rw [hv,hw,unitaryBlockTopProgression,UnitaryBlockDatum.leviContent]
  push_cast
  ring

theorem bottom_angular_site (i : Fin q) :
    (unitaryBottomSite d.lowestWeight i : ℂ) -
        (∑ j ∈ Finset.univ.filter (fun j ↦ d.bottomBlock j = d.bottomBlock i), compactEntry i j) =
      (d.angularWeight (.inr i) : ℂ) + 2 * (d.rhoRadical (d.bottomBlock i) : ℂ) := by
  let k := d.bottomBlock i
  let s := Finset.univ.filter (fun j ↦ d.bottomBlock j = k)
  have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  let t := (s.orderIsoOfFin (hd.2.2.2.1 k)).symm ⟨i,hi⟩
  have he : s.orderEmbOfFin (hd.2.2.2.1 k) t = i :=
    congrArg Subtype.val ((s.orderIsoOfFin (hd.2.2.2.1 k)).apply_symm_apply ⟨i,hi⟩)
  have hv := unitaryDatum_bottom_progression d hd k t
  change unitaryBottomSite d.lowestWeight (s.orderEmbOfFin (hd.2.2.2.1 k) t) = _ at hv
  have hw := Sites.ordered_compact_sum s (hd.2.2.2.1 k) t
  rw [he] at hv hw
  change (unitaryBottomSite d.lowestWeight i : ℂ) - (∑ j ∈ s, compactEntry i j) =
    ((d.leviContent k - (d.block k).orientationOffset : ℝ) : ℂ) + 2 * (d.rhoRadical k : ℂ)
  rw [hv,hw,unitaryBlockBottomProgression,UnitaryBlockDatum.leviContent]
  push_cast
  ring

end ClassicalFPP.SectionEight
