import ClassicalFPP.SectionEightChainBoundary
import ClassicalFPP.SectionEightRowShift
import ClassicalFPP.SectionEightExceptions
import ClassicalFPP.SectionEightWeights

/-! A unitary neighbour unfolds to a dominant exterior-square shift
unless the lowered coordinate is retained or touches the isolated zero. -/
noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ClassicalFPP.SectionEight
open SectionSix UnitaryBlockDatum
open StarCoordinates
variable {I : Type} [Fintype I] {S : Sites I} {p q : ℕ}
  {B : UnitaryBlockDatum p q} {s : ℝ} {d : ℕ} {t : ℤ}

theorem Longest.contact (L : Longest S d t) {x y : I}
    (h : (0 < S.val x ∧ S.val y ≤ 0 ∧ S.val y = S.val x - 4) ∨
      (S.val x < 0 ∧ 0 ≤ S.val y ∧ S.val y = S.val x + 4)) :
    x ∈ Set.range L.index ∨ d = 1 ∧ S.radius x = 4 := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · have := L.nonzero y
    rcases h with ⟨hx,hy,he⟩|⟨hx,hy,he⟩
    · have := L.strict_junction hx (show S.val y < 0 by omega)
      omega
    have := L.strict_junction (show 0 < S.val y by omega) hx
    omega
  by_cases hi : x ∈ Set.range L.index
  · exact .inl hi
  right
  have := L.outside_lower hd hi
  have := S.sign x
  omega

/-- If there is no compact site one step beyond either shifted entry,
the exterior-square change is dominant. -/
theorem shift_of_free {n : ℕ} {m : Fin n → ℤ} {hm : Antitone m}
    {hp : ∀ i j, m i % 2 = m j % 2} {i j : Fin n} {z : ℤ} (hz : z = 1 ∨ z = -1)
    (free : ∀ k, k = i ∨ k = j → ∀ l,
      (Sites.ofWeight m hm hp).val l ≠ (Sites.ofWeight m hm hp).val k + 4 * z) :
    Antitone (exteriorShift m i j z) := by
  cases n with
  | zero => exact fun x ↦ Fin.elim0 x
  | succ n =>
    apply Fin.antitone_iff_succ_le.mpr
    intro x
    have := hm (Fin.castSucc_le_succ x)
    have := hp x.castSucc x.succ
    have h₁ := fun h ↦ free x.succ h x.castSucc
    have h₂ := fun h ↦ free x.castSucc h x.succ
    simp only [Sites.ofWeight,Fin.val_succ,Fin.val_castSucc] at h₁ h₂
    unfold exteriorShift
    split_ifs <;> grind

namespace Rows
variable (R : Rows S B s) (L : Longest S d t) (hd : B.IsValid)

def lowered (ε : UnitaryDirection) (i : Fin p) (j : Fin q) :=
  if ε = .plus then R.bottom j else R.top i

include L hd in
theorem free {ε : UnitaryDirection} {i : Fin p} {j : Fin q}
    (hs : (B.lowestWeight.shift ε i j).IsDominantIntegral)
    (h₁ : ¬ R.blocked d (if ε = .plus then false else true) (lowerIndex B ε i j))
    (h₂ : R.lowered ε i j ∉ Set.range L.index) (x : I)
    (hx : x = R.top i ∨ x = R.bottom j) (y : I) :
    S.val y ≠ S.val x + 4 * sign ε := by
  intro he
  rcases hx with rfl|rfl
  · have hy := R.top_no_contact hd hs he
    have hi := R.plus i
    cases ε
    · simp [sign] at he
      omega
    simp [sign] at he
    rcases L.contact (x := R.top i) (y := y)
        (.inl ⟨hi,hy,by omega⟩) with h|⟨he',hr⟩
    · exact h₂ h
    exact h₁ ⟨he',_,hr,i,rfl,rfl⟩
  have hy := R.bottom_no_contact hd hs he
  have hj := R.minus j
  cases ε
  · simp [sign] at he
    rcases L.contact (x := R.bottom j) (y := y)
        (.inr ⟨hj,hy,by omega⟩) with h|⟨he',hr⟩
    · exact h₂ h
    exact h₁ ⟨he',_,hr,j,rfl,rfl⟩
  simp [sign] at he
  omega

theorem dominant {n : ℕ} {m : Fin n → ℤ} {hm : Antitone m}
    {hp : ∀ i j, m i % 2 = m j % 2} (R : Rows (Sites.ofWeight m hm hp) B s)
    (L : Longest (Sites.ofWeight m hm hp) d t) (hd : B.IsValid)
    {ε : UnitaryDirection} {i : Fin p} {j : Fin q}
    (hs : (B.lowestWeight.shift ε i j).IsDominantIntegral)
    (h₁ : ¬ R.blocked d (if ε = .plus then false else true) (lowerIndex B ε i j))
    (h₂ : R.lowered ε i j ∉ Set.range L.index) :
    Antitone (exteriorShift m (R.top i) (R.bottom j) (sign ε)) :=
  shift_of_free (sign_cases ε) (R.free L hd hs h₁ h₂)

end Rows
end ClassicalFPP.SectionEight
