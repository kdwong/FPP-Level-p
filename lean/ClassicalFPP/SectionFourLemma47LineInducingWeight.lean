import ClassicalFPP.SectionFourLemma47ResidualTensorWeight
import ClassicalFPP.SectionFourLemma47LineWeight


/-! Detection of the sign line parity in the enlarged inducing coefficient. -/

noncomputable section

open LieAlgebra WithConv Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n m R j b : ℕ}
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "W" => Fin j ⊕ Fin b

private local instance (l : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) := isKilling_sp

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
  (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)

local notation "M" => (originalSymplecticCartanPair m).pairCoordinates
local notation "plane" => (lemma47SplitInducingPlane (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)
local notation "line" => (lemma47SplitInducingLine (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)
local notation "indcoef" => (lemma47SplitInducingCoefficient (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)

/-- The diagonal units with one sign minus one and every other sign one. -/
def lemma47LineSignUnits (i l : W) : ℂˣ := if l = i then -1 else 1

private def oneLineSign (i : W) (l : W) : ℂ := (lemma47LineSignUnits i l : ℂ)

theorem lemma47LineSignUnits_square (i l : W) : (lemma47LineSignUnits i l : ℂ) ^ 2 = 1 := by
  unfold lemma47LineSignUnits
  split <;> norm_num

private theorem oneLineSign_square (i l : W) : oneLineSign i l ^ 2 = 1 :=
  lemma47LineSignUnits_square i l

/-- The compact probe of the sign on one line, with all other factors fixed. -/
def lemma47LineSignProbe
    (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)
    (i : Fin j ⊕ Fin b) :
    (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)) →ₐ[ℂ] ℂ :=
  lemma47SplitCompactProductPoint (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he
    (lemma47NativeDiagonalPoint m (fun _ ↦ 1)) (fun _ ↦ planeOrthogonalDiagonalPoint 1)
    (oneLineSign i) (oneLineSign_square i)

local notation "lprobe" => (lemma47LineSignProbe (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)

include e d hd he in
private theorem line_probe_factor (A : ℕ) (i l : W) (v : ℂ) :
    atPoint (lprobe i) (line A l).coaction v =
      oneLineSign i l ^ Sum.elim (fun _ ↦ A) (fun _ ↦ A - 1) l • v :=
  lemma47InducingLine_atProductPoint (n := n) (m := m) (R := R) (j := j) (b := b)
    e d hd he (lemma47NativeDiagonalPoint m (fun _ ↦ 1)) (fun _ ↦ planeOrthogonalDiagonalPoint 1)
    (oneLineSign i) (oneLineSign_square i) A l v

private theorem oneLineSign_product (A : ℕ) (i : W) :
    (∏ l : Fin j, oneLineSign i (.inl l) ^ A) * (∏ l : Fin b, oneLineSign i (.inr l) ^ (A - 1)) =
      (-1 : ℂ) ^ Sum.elim (fun _ ↦ A) (fun _ ↦ A - 1) i := by
  cases i with
  | inl i =>
    have h : (∏ l : Fin b, oneLineSign (.inl i) (.inr l) ^ (A - 1)) = 1 :=
      by simp [oneLineSign, lemma47LineSignUnits]
    rw [h, mul_one, Finset.prod_eq_single i]
    · simp [oneLineSign, lemma47LineSignUnits]
    · intro l _ hl
      simp [oneLineSign, lemma47LineSignUnits, hl]
    · simp
  | inr i =>
    have h : (∏ l : Fin j, oneLineSign (.inr i) (.inl l) ^ A) = 1 :=
      by simp [oneLineSign, lemma47LineSignUnits]
    rw [h, one_mul, Finset.prod_eq_single i]
    · simp [oneLineSign, lemma47LineSignUnits]
    · intro l _ hl
      simp [oneLineSign, lemma47LineSignUnits, hl]
    · simp

include e d hd he in
/-- The line probe acts by the prescribed sign on the whole coefficient. -/
theorem lemma47SplitInducingCoefficient_line_sign (A : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (H : Representations M) (i : W) (v : (indcoef A k hk H).V) :
    atPoint (lprobe i) (indcoef A k hk H).coaction v =
      (-1 : ℂ) ^ Sum.elim (fun _ ↦ A) (fun _ ↦ A - 1) i • v := by
  let L := lemma47SplitResidualModule I₀ e d hd he (Equiv.refl (Fin m)) H
  let ys := List.ofFn (fun l : Fin j ↦ line A (.inl l))
  let zs := List.ofFn (fun l : Fin b ↦ line A (.inr l))
  let Q := zs.foldr Representations.rationalTensorProduct L
  let T := ys.foldr Representations.rationalTensorProduct Q
  have hL : atPoint (lprobe i) L.coaction = (1 : ℂ) • LinearMap.id := by
    apply LinearMap.ext
    intro y
    have h := lemma47InducingResidual_atProductPoint (n := n) (m := m) (R := R) (j := j) (b := b)
      e d hd he (lemma47NativeDiagonalPoint m (fun _ ↦ 1)) (fun _ ↦ planeOrthogonalDiagonalPoint 1)
      (oneLineSign i) (oneLineSign_square i) H y
    have h0 : atPoint (lemma47NativeDiagonalPoint m (fun _ ↦ 1)) H.coaction y = y := by
      rw [lemma47NativeDiagonalPoint_one, atPoint_convOne]
    exact h.trans (h0.trans (one_smul ℂ y).symm)
  have hlin (l : W) : atPoint (lprobe i) (line A l).coaction =
      (oneLineSign i l ^ Sum.elim (fun _ ↦ A) (fun _ ↦ A - 1) l) • LinearMap.id := by
    apply LinearMap.ext
    intro y
    simpa only [LinearMap.smul_apply, LinearMap.id_apply] using line_probe_factor e d hd he A i l y
  let a₀ (l : Fin b) := oneLineSign i (.inr l) ^ (A - 1)
  let a₁ (l : Fin j) := oneLineSign i (.inl l) ^ A
  have hQ : atPoint (lprobe i) Q.coaction = (∏ l, a₀ l) • LinearMap.id := by
    rw [← mul_one (∏ l, a₀ l)]
    exact pairTensorFold_atPoint_eq_smul (lprobe i) (fun l : Fin b ↦ line A (.inr l)) L
      a₀ 1 (fun l ↦ hlin (.inr l)) hL
  have hT : atPoint (lprobe i) T.coaction = ((∏ l, a₁ l) * (∏ l, a₀ l)) • LinearMap.id :=
    pairTensorFold_atPoint_eq_smul (lprobe i) (fun l : Fin j ↦ line A (.inl l)) Q
      a₁ (∏ l, a₀ l) (fun l ↦ hlin (.inl l)) hQ
  have hplane (l : Fin R) : atPoint (lprobe i) (plane k hk l).coaction = (1 : ℂ) • LinearMap.id := by
    apply LinearMap.ext
    intro y
    have h := lemma47InducingPlane_atProductPoint (n := n) (m := m) (R := R) (j := j) (b := b)
      e d hd he (lemma47NativeDiagonalPoint m (fun _ ↦ 1)) (fun _ ↦ planeOrthogonalDiagonalPoint 1)
      (oneLineSign i) (oneLineSign_square i) k hk l y
    have h0 : atPoint (planeOrthogonalDiagonalPoint 1) (planeDiscreteRationalCompact (k l) (hk l)) y = y := by
      rw [planeOrthogonalDiagonalPoint_one, atPoint_convOne]
    exact h.trans (h0.trans (one_smul ℂ y).symm)
  have h := pairTensorFold_atPoint_eq_smul (lprobe i) (plane k hk) T (fun _ ↦ 1)
    ((∏ l, a₁ l) * (∏ l, a₀ l)) hplane hT
  have hprod : ((∏ _ : Fin R, (1 : ℂ)) * ((∏ l, a₁ l) * (∏ l, a₀ l))) =
      (-1 : ℂ) ^ Sum.elim (fun _ ↦ A) (fun _ ↦ A - 1) i := by
    rw [Finset.prod_const_one, one_mul]
    exact oneLineSign_product A i
  rw [hprod] at h
  exact LinearMap.congr_fun h v

include e d hd he in
/-- The line exponent of any nonzero diagonal eigenvector has the parity
of the specified inducing sign. -/
theorem lemma47SplitInducingCoefficient_line_parity (A : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (H : Representations M) (i : W) (a : ℤ) (v : (indcoef A k hk H).V) (hv : v ≠ 0)
    (h : atPoint (lprobe i) (indcoef A k hk H).coaction v = (((-1 : ℂˣ) ^ a).val : ℂ) • v) :
    ∃ r : ℤ, a = (Sum.elim (fun _ ↦ A) (fun _ ↦ A - 1) i : ℕ) + 2 * r := by
  apply lemma47_lineWeight_of_character
  exact smul_left_injective ℂ hv (h.symm.trans (lemma47SplitInducingCoefficient_line_sign e d hd he A k hk H i v))

end ClassicalFPP.SectionFour
