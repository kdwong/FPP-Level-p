import ClassicalFPP.SectionEightTranslatedRows
import ClassicalFPP.SectionEightUnitaryTrace

/-! The common displacement between the sites of the integral rows and the folded absolute sites. -/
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
variable (k : Fin n)
local notation "ε₀" => ((Sites.radius S k % 2 : ℤ) : ℝ)

theorem integralRow_eq {r : ℕ} (m : ℕ) (f : Fin r → Fin n) (i : Fin r) :
    (S.integralRow m f i : ℝ) = ((S.radius (f i) : ℝ) - ε₀) / 2 + 2 * ((m : ℝ) + i.val) := by
  have he : S.radius (f i) - S.radius k % 2 = 2 * (((S.radius (f i) / 2).toNat : ℕ) : ℤ) := by
    have := S.radius_nonneg (f i)
    have := S.radius_parity (f i) k
    omega
  have hr : (S.radius (f i) : ℝ) - ε₀ = 2 * (((S.radius (f i) / 2).toNat : ℕ) : ℝ) := by
    exact_mod_cast he
  rw [integralRow,hr]
  push_cast
  ring

/-- An additional integral determinant power makes both compact rows
nonnegative. The last term removes the common half-integral part. -/
def rowTwist : ℝ :=
  S.componentTrace a ha + 2 * ((p₀ : ℝ) + q₀) - ε₀ / 2

theorem rowTop_site (i : Fin p₀) :
    (S.radius ((top₀) i) : ℝ) / 2 = unitaryTopSite (S.rowWeight a) i +
      (S.componentTrace a ha - S.rowTwist a ha k) := by
  simp only [unitaryTopSite,rowWeight,quaternionicUnitaryWeight,rowTop,rowTwist,S.integralRow_eq k]
  ring

theorem rowBottom_site (j : Fin q₀) :
    (S.radius ((bot₀) j) : ℝ) / 2 = unitaryBottomSite (S.rowWeight a) j +
      (S.componentTrace a ha - S.rowTwist a ha k) := by
  simp only [unitaryBottomSite,rowWeight,quaternionicUnitaryWeight,rowBottom,rowTwist,S.integralRow_eq k]
  ring

end Sites

end ClassicalFPP.SectionEight
