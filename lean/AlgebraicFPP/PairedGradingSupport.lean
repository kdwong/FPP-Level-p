import ClassicalFPP.PairedLevel

/-! The support of an orthogonal grading on a pair of opposite components. -/
noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Classical TensorProduct
namespace ClassicalFPP
namespace CompactFactor
set_option autoImplicit false
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 750000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {J : Type} [Fintype J] [DecidableEq J]
  {I : Type} [Fintype I] [DecidableEq I]
  {o : J → J} {s : Set J} {d : J → ℂ} {a : ℂ} {j : I → J}
local notation "L₀" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)

namespace PairedLevel
variable (E : PairedLevel o s d a j) (v : J → ℝ)
  (hv : ∀ i, v (o i) = -v i) (p : ℝ → Prop)

include E hv

/-- On a pair of opposite levels, the same grading difference
occurs on an entry and on its skew-adjoint partner. -/
theorem difference_support (X : L₀) (hs : Supported s X.val)
    (hc : ⁅X.val,diagonal d⁆ = 0)
    (hz : ∀ i k, p (v (j i) - v (j k)) → X.val (j i) (j k) = 0)
    (b c : J) (hp : p (v b - v c)) : X.val b c = 0 := by
  by_contra hn
  have he := (commute_diagonal_iff _ _).mp hc b c hn
  have hzero (u w : J) (hu : d u = a) (hw : d w = a)
      (h : p (v u - v w)) : X.val u w = 0 := by
    obtain ⟨i,rfl⟩ := (E.image u).mpr hu
    obtain ⟨k,rfl⟩ := (E.image w).mpr hw
    exact hz i k h
  rcases (E.support b).mp (hs _ _ hn).1 with h|h
  · exact hn (hzero b c h (he.symm.trans h) hp)
  have hz' := hzero (o c) (o b) (by rw [E.odd,← he,h,neg_neg])
    (by rw [E.odd,h,neg_neg]) (by rw [hv,hv,neg_sub_neg]; exact hp)
  have hx := (mem_orthogonalPairingLieAlgebra_iff o E.involutive _).mp X.property b c
  rw [hz'] at hx
  exact hn (by simpa using hx.symm)

/-- If the complement is not refined, it contributes only its zero
grade. The other grades are read on the first signed level. -/
theorem refined_support_iff
    (hfix : ∀ b c, b ∉ s → d b = d c → v b = v c)
    (X : L₀) (Y : Matrix J J ℂ)
    (hs : Supported s X.val) (ht : Supported sᶜ Y)
    (hx : ⁅X.val,diagonal d⁆ = 0) (hy : ⁅Y,diagonal d⁆ = 0) :
    (∀ b c, p (v b - v c) → (X.val + Y) b c = 0) ↔
      (∀ i k, p (v (j i) - v (j k)) → X.val (j i) (j k) = 0) ∧ (p 0 → Y = 0) := by
  constructor
  · intro h
    constructor
    · intro i k hp
      have h₁ : j i ∈ s := (E.support _).mpr (Or.inl (E.eigen i))
      have h₂ : Y (j i) (j k) = 0 := by
        by_contra hn
        exact (ht _ _ hn).1 h₁
      simpa only [Matrix.add_apply,h₂,add_zero] using h _ _ hp
    intro hp
    ext b c
    change Y b c = 0
    by_contra hn
    have h₁ := (ht _ _ hn).1
    have h₂ := hfix b c h₁ ((commute_diagonal_iff _ _).mp hy _ _ hn)
    have h₃ : X.val b c = 0 := by
      by_contra hne
      exact h₁ (hs _ _ hne).1
    have h₄ := h b c (by rw [h₂,sub_self]; exact hp)
    rw [Matrix.add_apply,h₃,zero_add] at h₄
    exact hn h₄
  rintro ⟨h,h₀⟩ b c hp
  rw [Matrix.add_apply,E.difference_support v hv p X hs hx h b c hp,zero_add]
  by_contra hn
  have he := hfix b c (ht _ _ hn).1 ((commute_diagonal_iff _ _).mp hy _ _ hn)
  rw [he,sub_self] at hp
  exact hn (by simp only [h₀ hp,Matrix.zero_apply])

end PairedLevel
end CompactFactor

end ClassicalFPP
