import ClassicalFPP.SectionEightPositions
import ClassicalFPP.SectionEightJunction
import ClassicalFPP.SectionFourFoldedWeight
import ClassicalFPP.SectionFourUnitaryReversalSites

/-! The two unitary rows for quaternionic orthogonal groups. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight
open SectionFour
variable {p q : ℕ} (m : Fin (p+q) → ℤ) (δ : ℤ)

/-- Fold the negative sites, reversing both order and sign. The scalar
$-δ/2$ removes the half-determinant when $δ=1$. -/
def folded : UnitaryWeight p q :=
  ⟨fun i ↦ ((m (foldedTopIndex q i) : ℝ) - δ) / 2 + q,
   fun j ↦ (-(m (foldedBottomIndex p j) : ℝ) - δ) / 2 + p⟩

theorem folded_dominant (hm : Antitone m) (hp : ∀ k, m k % 2 = δ % 2) :
    (folded m δ).IsDominantIntegral := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hij
    have h : (m (foldedTopIndex q j) : ℝ) ≤ m (foldedTopIndex q i) := by
      exact_mod_cast hm (show foldedTopIndex q i ≤ foldedTopIndex q j from hij)
    simp only [folded]
    linarith
  · intro i j hij
    have hij' : foldedBottomIndex p j ≤ foldedBottomIndex p i := by
      change p + j.rev.val ≤ p + i.rev.val
      exact Nat.add_le_add_left (show j.rev.val ≤ i.rev.val from Fin.rev_le_rev.mpr hij) _
    have h : (m (foldedBottomIndex p i) : ℝ) ≤ m (foldedBottomIndex p j) := by
      exact_mod_cast hm hij'
    simp only [folded]
    linarith
  · intro i
    let k := foldedTopIndex q i
    have he : m k - δ = 2 * ((m k - δ)/2) := by have := hp k; omega
    refine ⟨(m k - δ)/2 + q, ?_⟩
    have h : (m k : ℝ) - δ = 2 * (((m k - δ)/2 : ℤ) : ℝ) := by exact_mod_cast he
    change ((m k : ℝ) - δ) / 2 + q = _
    rw [h,Int.cast_add,Int.cast_natCast]
    ring
  intro j
  let k := foldedBottomIndex p j
  have he : -m k - δ = 2 * ((-m k - δ)/2) := by have := hp k; omega
  refine ⟨(-m k - δ)/2 + p, ?_⟩
  have h : -(m k : ℝ) - δ = 2 * (((-m k - δ)/2 : ℤ) : ℝ) := by exact_mod_cast he
  change (-(m k : ℝ) - δ) / 2 + p = _
  rw [h,Int.cast_add,Int.cast_natCast]
  ring

theorem determinant_shift :
    (q : ℤ) + (p - 1 : ℤ) = p + (q : ℤ) - 1 ∧
    (p : ℤ) + (q - 1 : ℤ) = p + (q : ℤ) - 1 := by omega

variable {m} (hm : Antitone m) (hp : ∀ i j, m i % 2 = m j % 2)
variable (hc : ∀ i, 0 < (Sites.ofWeight m hm hp).val i ↔ i.val < p)

include hc in
theorem folded_top (i : Fin p) :
    unitaryTopSite (folded m δ) i = ((Sites.ofWeight m hm hp).radius (foldedTopIndex q i) : ℝ) / 2 - δ/2 := by
  have hs := (hc (foldedTopIndex q i)).mpr i.isLt
  rw [Sites.radius,abs_of_pos hs]
  simp only [unitaryTopSite,folded,Sites.ofWeight,foldedTopIndex,Fin.val_castAdd]
  push_cast
  ring

include hc in
theorem folded_bottom (j : Fin q) :
    unitaryBottomSite (folded m δ) j = ((Sites.ofWeight m hm hp).radius (foldedBottomIndex p j) : ℝ) / 2 - δ/2 := by
  have hs : (Sites.ofWeight m hm hp).val (foldedBottomIndex p j) ≤ 0 := le_of_not_gt (by
    intro he
    have h := (hc (foldedBottomIndex p j)).mp he
    change p + j.rev.val < p at h
    omega)
  have he : (j.rev.val : ℝ) + j.val + 1 = q := by
    exact_mod_cast (show j.rev.val + j.val + 1 = q by rw [Fin.val_rev]; omega)
  rw [Sites.radius,abs_of_nonpos hs]
  simp only [unitaryBottomSite,folded,Sites.ofWeight,foldedBottomIndex,Fin.val_natAdd]
  push_cast
  linarith

end ClassicalFPP.SectionEight
