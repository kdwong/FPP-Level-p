import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SplitCartan
import AlgebraicFPP.Symplectic.QuaternionicRows

/-! Recover the discrete factors in §4 from the signed infinitesimal
character and the compact content. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 360000

namespace ClassicalFPP.SectionFour.RealFineSupport
open SectionFive
variable (d : RealFineSupport)

/-- Separate positive and negative compact coordinates. In the negative
row use absolute values, as for a unitary block. -/
def pairedRows : CartanData where
  upper := d.single.filter (0 < ·)
  lower := (d.single.filter (· < 0)).map Neg.neg
  pairs := d.planes
  disjoint := by
    intro x hx h
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp h
    exact d.regular y (Multiset.mem_filter.mp hy).1 (Multiset.mem_filter.mp hx).1
  dominant := d.dominant

private theorem positive_contents (x : ℝ) (hx : x ∈ d.planes.map Prod.fst) : 0 < x := by
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hx
  exact d.positive _ hz

private theorem negative_contents (x : ℝ)
    (hx : x ∈ (d.planes.map Prod.fst).map Neg.neg) : x < 0 := by
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
  exact neg_neg_of_pos (d.positive_contents _ hy)

theorem pairedRows_top :
    d.pairedRows.top = d.compact.filter (0 < ·) := by
  have h₀ : (Multiset.replicate d.lines.card (0 : ℝ)).filter (0 < ·) = 0 :=
    Multiset.filter_eq_nil.mpr fun x hx ↦ by rw [(Multiset.mem_replicate.mp hx).2]; simp
  simp only [compact,Multiset.filter_add,h₀,Multiset.filter_eq_self.mpr d.positive_contents,
    Multiset.filter_eq_nil.mpr (fun x hx ↦ (d.negative_contents x hx).not_gt),add_zero]
  rfl

theorem pairedRows_bottom :
    d.pairedRows.bottom = (d.compact.filter (· < 0)).map Neg.neg := by
  have h₀ : (Multiset.replicate d.lines.card (0 : ℝ)).filter (· < 0) = 0 :=
    Multiset.filter_eq_nil.mpr fun x hx ↦ by rw [(Multiset.mem_replicate.mp hx).2]; simp
  simp only [compact,Multiset.filter_add,h₀,Multiset.filter_eq_self.mpr d.negative_contents,
    Multiset.filter_eq_nil.mpr (fun x hx ↦ (d.positive_contents x hx).not_gt),zero_add,add_zero]
  simp [CartanData.bottom,pairedRows,Multiset.map_add,Multiset.map_map]

theorem unpaired_signed :
    d.pairedRows.upper + d.pairedRows.lower.map Neg.neg = d.single := by
  have h : d.single.filter (· < 0) = d.single.filter (fun x ↦ ¬ 0 < x) := by
    apply Multiset.filter_congr
    intro x hx
    have hx₀ : x ≠ 0 := by
      rintro rfl
      exact d.regular 0 hx (by simpa using hx)
    exact ⟨fun hl ↦ hl.not_gt, fun hn ↦ lt_of_le_of_ne (not_lt.mp hn) hx₀⟩
  simpa [pairedRows,Multiset.map_map,h] using Multiset.filter_add_not (0 < ·) d.single

theorem pairedRows_cartan :
    d.pairedRows.cartan = d.signedBlocks.map (fun z ↦ (z.1,z.2-z.1)) := by
  have hu : (d.pairedRows.upper + d.pairedRows.lower) = d.single.map abs := by
    conv => rhs; rw [← d.unpaired_signed,Multiset.map_add,Multiset.map_map]
    apply congrArg₂ (· + ·)
    · conv => lhs; rw [← Multiset.map_id d.pairedRows.upper]
      apply Multiset.map_congr rfl
      exact fun x hx ↦ (abs_of_pos (Multiset.mem_filter.mp hx).2).symm
    · conv => lhs; rw [← Multiset.map_id d.pairedRows.lower]
      apply Multiset.map_congr rfl
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
      simp [abs_of_neg (Multiset.mem_filter.mp hy).2]
  rw [CartanData.cartan,hu]
  simp only [signedBlocks,Multiset.map_add,Multiset.map_map,Function.comp_def,
    sub_self,add_sub_cancel_left,sub_right_comm,zero_sub,pairedRows]
  rw [show (fun z : ℝ × ℝ ↦ (z.1,z.2)) = id by rfl,Multiset.map_id]

/-- Compact contents and signed restored coordinates determine all the
unmatched entries and all the plane parameters, even when a plane has
exponent zero. The characters of the real lines are independent data. -/
theorem discrete_eq_of_signed {e : RealFineSupport}
    (hc : d.compact = e.compact) (hv : d.signedBlocks = e.signedBlocks) :
    d.single = e.single ∧ d.planes = e.planes := by
  have h : d.pairedRows = e.pairedRows := CartanData.eq_of_cartan
    (by rw [pairedRows_top,hc,pairedRows_top])
    (by rw [pairedRows_bottom,hc,pairedRows_bottom])
    (by rw [pairedRows_cartan,hv,pairedRows_cartan])
  exact ⟨by rw [← unpaired_signed,← e.unpaired_signed,h],congrArg CartanData.pairs h⟩

#print axioms discrete_eq_of_signed
end ClassicalFPP.SectionFour.RealFineSupport
