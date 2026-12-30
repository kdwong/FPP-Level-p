import ClassicalFPP.SectionEightChainPosition

/-! Adjacent sites on a shifted unitary row. -/
noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ClassicalFPP.SectionEight
open SectionSix UnitaryBlockDatum
open SectionFour
variable {I : Type} [Fintype I] {S : Sites I} {p q : ℕ}
  {B : UnitaryBlockDatum p q} {s : ℝ} {d : ℕ} {t : ℤ}

private theorem no_shift {a : Fin p → ℝ} {u : ℝ} (hu : u = 1 ∨ u = -1)
    (ha : Antitone a) (i : Fin p) (hs : Antitone fun k ↦ a k + if k = i then u else 0)
    (l : Fin p) : a l - 2 * l.val ≠ a i - 2 * i.val + 2 * u := by
  intro h
  rcases lt_trichotomy l i with hli | rfl | hil
  · have hv : (l.val : ℝ) + 1 ≤ i.val := by
      exact_mod_cast (show l.val + 1 ≤ i.val from hli)
    have hm := hs hli.le
    simp [hli.ne] at hm
    rcases hu with rfl|rfl <;> linarith [ha hli.le]
  · rcases hu with rfl|rfl <;> linarith
  have hv : (i.val : ℝ) + 1 ≤ l.val := by
    exact_mod_cast (show i.val + 1 ≤ l.val from hil)
  have hm := hs hil.le
  simp [hil.ne'] at hm
  rcases hu with rfl|rfl <;> linarith [ha hil.le]

theorem Sites.close {x y : I} (h₁ : S.val y ≤ S.val x + 4) (h₂ : S.val x ≤ S.val y + 4) :
    |S.content x - S.content y| ≤ 1 := by
  have h₃ := S.radius_nonneg x
  have h₄ := S.radius_nonneg y
  have hx := S.sign x
  have hy := S.sign y
  apply abs_le.mpr
  constructor
  · linarith [S.content_close (show S.radius y ≤ S.radius x + 4 from by omega)]
  linarith [S.content_close (show S.radius x ≤ S.radius y + 4 from by omega)]

namespace Rows
variable (R : Rows S B s) (hd : B.IsValid)

def sign (ε : UnitaryDirection) : ℤ := if ε = .plus then 1 else -1

theorem sign_cases (ε : UnitaryDirection) : sign ε = 1 ∨ sign ε = -1 := by
  unfold sign
  split <;> simp

include hd in
theorem top_no_contact {ε : UnitaryDirection} {i : Fin p} {j : Fin q}
    (hs : (B.lowestWeight.shift ε i j).IsDominantIntegral) {x : I}
    (h : S.val x = S.val (R.top i) + 4 * sign ε) : S.val x ≤ 0 := by
  by_contra! hx
  have he := sign_cases ε
  obtain ⟨l,rfl⟩ := R.maximal_top i x hx (Sites.close (by omega) (by omega))
  have ht : (S.radius (R.top l) : ℝ) = S.radius (R.top i) + 4 * (sign ε : ℝ) := by
    exact_mod_cast (show S.radius (R.top l) = S.radius (R.top i) + 4 * sign ε from by
      rw [Sites.radius,Sites.radius,abs_of_pos hx,abs_of_pos (R.plus i),h])
  have ua : Antitone fun k ↦ B.lowestWeight.top k + if k = i then (sign ε : ℝ) else 0 := by
    cases ε <;> simpa [UnitaryWeight.shift,sign] using hs.1
  have he' : (sign ε : ℝ) = 1 ∨ (sign ε : ℝ) = -1 := by exact_mod_cast he
  apply no_shift he' hd.2.2.2.2.2.2.1 i ua l
  have h₁ := R.top_site i
  have h₂ := R.top_site l
  unfold unitaryTopSite at h₁ h₂
  linarith

include hd in
theorem bottom_no_contact {ε : UnitaryDirection} {i : Fin p} {j : Fin q}
    (hs : (B.lowestWeight.shift ε i j).IsDominantIntegral) {x : I}
    (h : S.val x = S.val (R.bottom j) + 4 * sign ε) : 0 ≤ S.val x := by
  by_contra! hx
  have he := sign_cases ε
  obtain ⟨l,rfl⟩ := R.maximal_bottom j x hx (Sites.close (by omega) (by omega))
  have ht : (S.radius (R.bottom l) : ℝ) = S.radius (R.bottom j) + 4 * (-(sign ε : ℝ)) := by
    exact_mod_cast (show S.radius (R.bottom l) = S.radius (R.bottom j) + 4 * (-sign ε) from by
      rw [Sites.radius,Sites.radius,abs_of_neg hx,abs_of_neg (R.minus j)]; omega)
  have ua : Antitone fun k ↦ B.lowestWeight.bottom k + if k = j then -(sign ε : ℝ) else 0 := by
    have heq : (fun k ↦ B.lowestWeight.bottom k + if k = j then -(sign ε : ℝ) else 0) =
        (B.lowestWeight.shift ε i j).bottom := by
      funext k
      cases ε <;> by_cases h : k = j <;> simp [UnitaryWeight.shift,sign,h,sub_eq_add_neg]
    rw [heq]
    exact hs.2.1
  have he' : -(sign ε : ℝ) = 1 ∨ -(sign ε : ℝ) = -1 := by
    rcases he with h'|h' <;> simp [h']
  apply no_shift he' hd.2.2.2.2.2.2.2.1 j ua l
  have h₁ := R.bottom_site j
  have h₂ := R.bottom_site l
  unfold unitaryBottomSite at h₁ h₂
  linarith

end Rows
end ClassicalFPP.SectionEight
