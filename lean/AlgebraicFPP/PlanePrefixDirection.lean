import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRowCost

/-! Simultaneous initial rotations give weakly dominant directions for
both compact rows. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)

variable {r b : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  (hr : r ≤ b) (E : Basis (Fin r ⊕ Fin b) ℂ V)

def pairedPlane (i : Fin r) : V := E (.inl i) + E (.inr (Fin.castLE hr i))

def pairedPrefix (k : ℕ) : V := ∑ i : Fin r, if i.val < k then pairedPlane hr E i else 0

theorem pairedPrefix_left (k : ℕ) (i : Fin r) :
    E.dualBasis (.inl i) (pairedPrefix hr E k) = if i.val < k then 1 else 0 := by
  rw [pairedPrefix,map_sum,Finset.sum_eq_single i]
  · split <;> simp [pairedPlane]
  · intro j _ hj
    split <;> simp [pairedPlane,Ne.symm hj]
  · simp

theorem pairedPrefix_right {k : ℕ} (hk : k ≤ r) (i : Fin b) :
    E.dualBasis (.inr i) (pairedPrefix hr E k) = if i.val < k then 1 else 0 := by
  by_cases hi : i.val < k
  · let j : Fin r := ⟨i.val,lt_of_lt_of_le hi hk⟩
    rw [if_pos hi,pairedPrefix,map_sum,Finset.sum_eq_single j]
    · simp [pairedPlane, show j.val < k from hi,show Fin.castLE hr j = i from rfl]
    · intro t _ ht
      have h : Fin.castLE hr t ≠ i := fun e ↦ ht (Fin.ext (congrArg (@Fin.val b) e))
      split <;> simp [pairedPlane,Ne.symm h]
    · simp
  rw [if_neg hi,pairedPrefix,map_sum]
  apply Finset.sum_eq_zero
  intro t _
  split
  · next h =>
    have hn : Fin.castLE hr t ≠ i := fun e ↦ hi ((congrArg Fin.val e : t.val = i.val) ▸ h)
    simp [pairedPlane,Ne.symm hn]
  exact map_zero _

theorem prefix_weakly_dominant {n ε k : ℕ} (f : Fin n → Dual ℂ V)
    {H T : V} (hp : ∀ i, 0 < (f i H).re) (hs : StrictAnti fun i ↦ (f i H).re)
    (ht : ∀ i, f i T = if i.val < k then 1 else 0)
    {γ : Dual ℂ V} (hg : γ ∈ compactRowCoordinateRoots (Fin ε) f)
    (hneg : (γ H).re < 0) : (γ T).re ≤ 0 := by
  have hn (i) : 0 ≤ (f i T).re := by rw [ht]; split <;> simp
  rcases hg.2 with ⟨_,i,rfl|rfl⟩|⟨i,j,_,rfl|rfl|rfl⟩
  · exact False.elim ((hp i).asymm hneg)
  · simpa using hn i
  · simp only [LinearMap.sub_apply,Complex.sub_re,sub_neg] at hneg
    have he : (j : ℕ) < i := lt_of_not_ge fun h ↦ hneg.not_ge (hs.antitone (Fin.le_def.mpr h))
    simp only [LinearMap.sub_apply,Complex.sub_re,sub_nonpos,ht]
    split_ifs <;> first | omega | simp
  · simp only [LinearMap.add_apply,Complex.add_re] at hneg
    linarith [hp i,hp j]
  simp only [LinearMap.neg_apply,LinearMap.add_apply,Complex.neg_re,Complex.add_re,neg_nonpos]
  exact add_nonneg (hn i) (hn j)

structure PlaneChamber (H : V) : Prop where
  positive : ∀ i, 0 < (E.dualBasis i H).re
  left : StrictAnti fun i ↦ (E.dualBasis (.inl i) H).re
  right : StrictAnti fun i ↦ (E.dualBasis (.inr i) H).re

theorem PlaneChamber.dominant {k : ℕ} (hk : k ≤ r) {H : V} (h : PlaneChamber E H)
    {γ : Dual ℂ V}
    (hg : γ ∈ compactRowCoordinateRoots (Fin 0) (fun i ↦ E.dualBasis (.inl i)) ∪
      compactRowCoordinateRoots (Fin 1) (fun j ↦ E.dualBasis (.inr j)))
    (hneg : (γ H).re < 0) : (γ (pairedPrefix hr E k)).re ≤ 0 :=
  hg.elim (fun hl ↦ prefix_weakly_dominant _ (fun _ ↦ h.positive _) h.left
    (pairedPrefix_left hr E k) hl hneg)
    (fun hr' ↦ prefix_weakly_dominant _ (fun _ ↦ h.positive _) h.right
      (pairedPrefix_right hr E hk) hr' hneg)

#print axioms PlaneChamber.dominant
end ClassicalFPP.SectionSeven
