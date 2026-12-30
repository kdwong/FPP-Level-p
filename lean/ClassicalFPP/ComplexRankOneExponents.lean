import ClassicalFPP.ComplexRankOneCharacter

/-! The logarithmic derivatives of the two kernel factors give the change of character. -/
noncomputable section
open LieAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP

namespace ComplexRankOne
variable {g ι : Type} [LieRing g] [LieAlgebra ℂ g] (L : ComplexRankOne g ι)
local notation "E" => L.e
local notation "F" => L.f
local notation "H" => L.coroot
local notation "A" => L.axis
local notation "B" => L.form
local notation "P" i:arg => L.down i
local notation "Q" i:arg => L.up i

variable [Fintype ι]

def plus (ι : Type) [Fintype ι] (t x : ℝ) : ℝ := x - ((Fintype.card ι:ℝ)+1)/2 + t
def minus (ι : Type) [Fintype ι] (t x : ℝ) : ℝ := x - ((Fintype.card ι:ℝ)+1)/2 - t

theorem regular (ι : Type) [Fintype ι] {t x : ℝ} (ht : |t| ≤ 1/2) (hx : 0 < x) :
    0 < plus ι t x + ((Fintype.card ι:ℝ)+1) ∧
    0 < minus ι t x + ((Fintype.card ι:ℝ)+1) := by
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  unfold plus minus
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]

theorem reflection_identity {S Z : g} (hs : L.Commutes (S-A))
    (hz : Z ∈ nonnegativeAdjointSubalgebra S) (Y : g) (η : Module.Dual ℂ g)
    (hη : η Y = η Z) (t x : ℝ) :
    L.exponent η t x (Y - L.correction Y) +
      ∑ j, L.coefficient j Y * η (L.rotation j) =
    L.exponent η t (-x) Z + (∑ j, L.coefficient j ⁅L.rotation j,Y⁆) +
      (plus ι t x:ℂ) * (B F Y + B E Z) + (minus ι t x:ℂ) * (B E Y + B F Z) := by
  have hh := (hs.defects_zero hz).1
  rw [L.defect_eq] at hh
  rw [L.corrected_exponent,hη,L.divergence,exponent,plus,minus]
  push_cast
  linear_combination (t:ℂ) * hh

end ComplexRankOne
end ClassicalFPP
