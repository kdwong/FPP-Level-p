import ClassicalFPP.PairedMatrixSupport

/-! The two weights of an off-diagonal paired unit. -/
noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Classical TensorProduct
namespace ClassicalFPP.CompactFactor
set_option autoImplicit false
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 750000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {J : Type} [Fintype J] [DecidableEq J]
  (o : J → J) (ho : Function.Involutive o)
local notation "R" => orthogonalPairingRootVector o ho
local notation "E" i:arg j:arg => (Matrix.single i j (1 : ℂ) : Matrix J J ℂ)

local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)

def axis (i k : J) : ℂ := (if k = i then 1 else 0) - (if k = o i then 1 else 0)

include ho in
theorem axis_opp (i k : J) : axis o i (o k) = -axis o i k := by
  have h : o k = i ↔ k = o i := ⟨fun he ↦ by rw [← he,ho],fun he ↦ by rw [he,ho]⟩
  simp only [axis,h,ho.injective.eq_iff,neg_sub]

theorem axis_lie (i j k : J) :
    ⁅R i i,R j k⁆ = (axis o i j - axis o i k) • R j k := by
  have h : R i i = orthogonalPairingDiagonal o ho (axis o i) (axis_opp o ho i) :=
    Subtype.ext (orthogonalPairingRootVector_eq_diagonal o ho i)
  rw [h,lie_orthogonalPairingDiagonal_rootVector]

theorem axis_touches (i : J) (X : L) {c : ℂ} (hc : c ≠ 0)
    (hl : ⁅R i i,X⁆ = c • X) {a b : J} (hx : X.val a b ≠ 0) :
    (a = i ∨ a = o i) ∨ (b = i ∨ b = o i) := by
  by_contra! h
  have he : ⁅(R i i).val,X.val⁆ a b = (c • X.val) a b :=
    congrArg (fun Y : L ↦ Y.val a b) hl
  rw [orthogonalPairingRootVector_eq_diagonal,Ring.lie_def,Matrix.sub_apply,
    Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul] at he
  simp only [if_neg h.1.1,if_neg h.1.2,if_neg h.2.1,if_neg h.2.2,sub_zero,
    zero_mul,mul_zero] at he
  exact mul_ne_zero hc hx he.symm

theorem paired_supported {s : Set J} (hs : ∀ i, o i ∈ s ↔ i ∈ s)
    {i j : J} (hi : i ∈ s) (hj : j ∈ s) : Supported s (R i j).val := by
  have h {a b : J} (ha : a ∈ s) (hb : b ∈ s) : Supported s (E a b) := by
    intro x y hx
    by_cases h₁ : a = x
    · subst x
      by_cases h₂ : b = y
      · subst y; exact ⟨ha,hb⟩
      exact (hx (by simp [Matrix.single_apply,h₂,Ne.symm h₂])).elim
    exact (hx (by simp [Matrix.single_apply,h₁,Ne.symm h₁])).elim
  exact (h hi hj).sub (h ((hs j).mpr hj) ((hs i).mpr hi))

theorem paired_support_of_axes {s : Set J} (hs : ∀ i, o i ∈ s ↔ i ∈ s)
    {i j : J} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) (hn : i ≠ o j)
    (X : L) (h₁ : ⁅R i i,X⁆ = (-1 : ℂ) • X) (h₂ : ⁅R j j,X⁆ = (1 : ℂ) • X) :
    Supported s X.val := by
  have in_s {a k : J} (hk : k ∈ s) (h : a = k ∨ a = o k) : a ∈ s :=
    h.elim (fun he ↦ he.symm ▸ hk) (fun he ↦ he.symm ▸ (hs k).mpr hk)
  have disj {a : J} (h : a = i ∨ a = o i) (e : a = j ∨ a = o j) : False := by
    rcases h with rfl|rfl
    · exact e.elim hne hn
    rcases e with rfl|he
    · exact hn (ho i).symm
    exact hne (ho.injective he)
  intro a b hx
  rcases axis_touches o ho i X (by norm_num : (-1:ℂ) ≠ 0) h₁ hx with ha|hb <;>
    rcases axis_touches o ho j X one_ne_zero h₂ hx with ha'|hb'
  · exact (disj ha ha').elim
  · exact ⟨in_s hi ha,in_s hj hb'⟩
  · exact ⟨in_s hj ha',in_s hi hb⟩
  exact (disj hb hb').elim

end ClassicalFPP.CompactFactor
