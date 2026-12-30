import AlgebraicFPP.RealPlaneIndices
import AlgebraicFPP.RealAngularOrder

/-! A degree greater than one accounts for a whole plane, and each
remaining degree for one real coordinate. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
namespace ClassicalFPP.SectionNine.TypeBD

variable {n N : ℕ} {odd : Bool}
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n

open Rows

def planeRow (hN : N = 2*n + odd.toNat) (μ : Fin N → ℕ) : Fin n → ℝ :=
  fun i ↦ (μ (Fin.castLE (by omega : n ≤ N) i) : ℝ)

variable {μ : Fin N → ℕ} (hN : N = 2*n + odd.toNat) (hm : Rows.Admissible N μ)
local notation "I" => Fin (N - column μ 2)

include hN hm in
theorem large_planes : column μ 2 ≤ n := by
  have ha := hm.2
  have hb := two_le_one μ
  have hc : odd.toNat ≤ 1 := by cases odd <;> decide
  omega

include hm in
theorem planeRow_antitone : Antitone (planeRow hN μ) := by
  intro i j hij
  exact Nat.cast_le.mpr (hm.1 (show Fin.castLE (by omega : n ≤ N) i ≤
    Fin.castLE (by omega : n ≤ N) j from hij))

theorem planeRow_nonneg (μ : Fin N → ℕ) (i : Fin n) : 0 ≤ planeRow hN μ i := by
  unfold planeRow
  positivity

include hm in
theorem plane_large (i : Fin n) : 1 < planeRow hN μ i ↔ i.val < column μ 2 := by
  rw [planeRow]
  exact_mod_cast (below_column hm.1 2 (Fin.castLE (by omega : n ≤ N) i)).symm

include hm in
theorem flat_row_iff : (∀ i, planeRow hN μ i ≤ 1) ↔ column μ 2 = 0 := by
  constructor
  · intro h
    by_contra hn
    have hh := large_planes hN hm
    let i : Fin n := ⟨0,by omega⟩
    exact (h i).not_gt ((plane_large hN hm i).mpr (Nat.pos_of_ne_zero hn))
  · intro he i
    rw [← not_lt,plane_large hN hm,he]
    exact Nat.not_lt_zero _

include hm in
theorem degree_large (i : I) : 2 ≤ realDegrees μ i ↔ i.val < column μ 2 :=
  (below_column hm.1 2 (Fin.castLE (Nat.sub_le N (column μ 2)) i)).symm

theorem slot_degree (j : J) :
    planeEntries (angularRow (planeRow hN μ)) j =
      let k := realDegrees μ (PlaneIndices.label hN (large_planes hN hm) j)
      if PlaneIndices.positive j then (realKind k).center else -(realKind k).center := by
  let c := column μ 2
  have hc : c ≤ n := large_planes hN hm
  rcases j with k|i|i
  · have hl : ¬ 2 ≤ realDegrees μ (PlaneIndices.label hN hc (.inl k)) := by
      rw [degree_large hm]
      change ¬ 2*n - c + k.val < c
      omega
    simp [planeEntries,realKind,hl,PlaneIndices.positive,FactorKind.center]
  · let t := PlaneIndices.label hN hc (.inr (.inl i))
    have he : (realDegrees μ t : ℝ) = planeRow hN μ i := rfl
    change angularRow (planeRow hN μ) i = (realKind (realDegrees μ t)).center
    by_cases hl : 2 ≤ realDegrees μ t
    · have hs : 1 < planeRow hN μ i := (plane_large hN hm i).mpr ((degree_large hm t).mp hl)
      simp [angularRow,shiftedRow,realKind,hl,FactorKind.center,he,max_eq_left (sub_nonneg.mpr hs.le)]
    · have hs : planeRow hN μ i ≤ 1 :=
        le_of_not_gt fun hh ↦ hl ((degree_large hm t).mpr ((plane_large hN hm i).mp hh))
      simp [angularRow,shiftedRow,realKind,hl,FactorKind.center,max_eq_right (sub_nonpos.mpr hs)]
  · let t := PlaneIndices.label hN hc (.inr (.inr i))
    change -angularRow (planeRow hN μ) i = -(realKind (realDegrees μ t)).center
    congr 1
    by_cases hl : i.val < c
    · have ht : t.val = i.val := if_pos hl
      have hh : 2 ≤ realDegrees μ t := (degree_large hm t).mpr (ht.symm ▸ hl)
      have hs := (plane_large hN hm i).mpr hl
      have he : (realDegrees μ t : ℝ) = planeRow hN μ i := by
        unfold realDegrees planeRow
        rw [show Fin.castLE (Nat.sub_le N (column μ 2)) t = Fin.castLE (by omega : n ≤ N) i
              from Fin.ext ht]
      simp [angularRow,shiftedRow,realKind,hh,FactorKind.center,he,max_eq_left (sub_nonneg.mpr hs.le)]
    · have ht : t.val = n + (i.val - c) := if_neg hl
      have hh : ¬ 2 ≤ realDegrees μ t := by
        rw [degree_large hm,ht]
        change ¬ n + (i.val-c) < c
        omega
      have hs : planeRow hN μ i ≤ 1 := le_of_not_gt fun h ↦ hl ((plane_large hN hm i).mp h)
      simp [angularRow,shiftedRow,realKind,hh,FactorKind.center,max_eq_right (sub_nonpos.mpr hs)]

end ClassicalFPP.SectionNine.TypeBD
