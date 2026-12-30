import ClassicalFPP.SectionEightUnitaryRows
import ClassicalFPP.SectionFiveQuaternionicUnitaryWeight

/-! Integral representatives of both rows after a single determinant translation. -/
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
open SectionFive
namespace Sites
variable (ha : 0 < a) (ho : StrictAnti S.val)

/-- An integral dominant row obtained from a decreasing list of absolute sites. -/
def integralRow {p : ℕ} (q : ℕ) (f : Fin p → Fin n) : Weight p :=
  fun i ↦ (S.radius (f i) / 2).toNat + 2 * (q + i.val)

theorem row_antitone {p : ℕ} (q : ℕ) (f : Fin p → Fin n)
    (h : ∀ i j, i < j → S.radius (f j) + 4 ≤ S.radius (f i)) :
    Antitone (S.integralRow q f) := by
  cases p with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ p =>
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    have hh := h _ _ (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
    have hn := S.radius_nonneg (f i.succ)
    simp only [integralRow,Fin.val_succ,Fin.val_castSucc]
    omega

def rowTop : Weight p₀ := S.integralRow q₀ (top₀)
def rowBottom : Weight q₀ := S.integralRow p₀ (bot₀)

include ha ho in
theorem rowTop_antitone : Antitone (S.rowTop a) := by
  apply S.row_antitone
  intro i j hij
  have h := (top₀).strictMono hij
  rw [radius,radius,abs_of_pos (S.top_positive a ha i),abs_of_pos (S.top_positive a ha j)]
  exact (S.spacing h.ne).resolve_left (by have := ho h; omega)

include ha ho in
theorem rowBottom_antitone : Antitone (S.rowBottom a) := by
  apply S.row_antitone
  intro i j hij
  have h : (bot₀) j < (bot₀) i :=
    (contentLevelIndex S.unitaryGrade (-a)).strictMono (Fin.rev_lt_rev.mpr hij)
  rw [radius,radius,abs_of_neg (S.bottom_negative a ha i),abs_of_neg (S.bottom_negative a ha j)]
  have := ho h
  have := S.spacing h.ne
  omega

def rowWeight : UnitaryWeight p₀ q₀ :=
  quaternionicUnitaryWeight (S.rowTop a) (S.rowBottom a)

include ha ho in
theorem row_dominant : (S.rowWeight a).IsDominantIntegral :=
  quaternionicUnitaryWeight_dominant _ _ (S.rowTop_antitone a ha ho) (S.rowBottom_antitone a ha ho)

end Sites

end ClassicalFPP.SectionEight
