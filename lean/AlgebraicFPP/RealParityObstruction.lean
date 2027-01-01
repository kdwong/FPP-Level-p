import SharedGK.Modules.Basic
import AlgebraicFPP.RealResidualLists

/-! Section 9.3. Two residual rows of odd length force a singular
parameter if each row separately comes from a Hermitian factor. -/

noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 520000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine

/-- In a nonempty row of odd length, the middle entry is its own
negative. This uses Hermiticity of the individual row. -/
theorem HasAngularFactors.zero_of_odd {n : ℕ} {a : Fin n → ℕ}
    {u : Fin n → ℝ} {kind : ℕ → FactorKind} {C : Set.range a → Factor → Prop}
    (h : HasAngularFactors a kind u C) (k : ℕ) (hk : Odd (TypeC.multiplicity a k)) :
    ∃ i, a i = k ∧ u i = 0 := by
  obtain ⟨l,hl⟩ := hk
  have hpos : 0 < (Finset.univ.filter fun i ↦ a i = k).card := by
    change 0 < TypeC.multiplicity a k
    omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hpos
  obtain ⟨d,e,ho,hJ,_⟩ := h ⟨k,i,(Finset.mem_filter.mp hi).2⟩
  have hd : d + 1 = TypeC.multiplicity a k := by
    simpa only [Fintype.card_fin,Fintype.card_subtype,TypeC.multiplicity] using Fintype.card_congr e
  let j : Fin (d + 1) := ⟨l,by omega⟩
  have hj : j.rev = j := by
    apply Fin.ext
    simp only [Fin.val_rev,j]
    omega
  have hz : u (e j.rev).val = -u (e j).val := hJ.reversal ho j
  rw [hj] at hz
  exact ⟨(e j).val,(e j).property,by linarith⟩

namespace TypeBD
open Rows PlaneIndices

/-- Both parities contribute zero to the diagonal spectrum. They
occupy distinct positions even after the common permutation. -/
theorem repeated_residual_zero {n N : ℕ} {odd : Bool} {μ : Fin N → ℕ}
    (hN : N = 2*n + odd.toNat) (hm : Admissible N μ)
    {u : Fin (N - column μ 2) → ℝ} {C : Set.range (realDegrees μ) → Factor → Prop}
    (h : HasAngularFactors (realDegrees μ) realKind u C)
    (he : Odd (evenCount μ)) (ho : Odd (oddCount μ)) :
    ∃ i j, i ≠ j ∧ realSpectrum hN hm u i = 0 ∧ realSpectrum hN hm u j = 0 := by
  obtain ⟨i,hi,hui⟩ := h.zero_of_odd 0 ((realDegrees_even hm).symm ▸ he)
  obtain ⟨j,hj,huj⟩ := h.zero_of_odd 1 ((realDegrees_odd hm).symm ▸ ho)
  let hL := large_planes hN hm
  refine ⟨entry hN hL true i,entry hN hL true j,?_,?_,?_⟩
  · intro heq
    have hij := congrArg (label hN hL) heq
    rw [label_entry,label_entry] at hij
    exact Nat.zero_ne_one (hi.symm.trans ((congrArg (realDegrees μ) hij).trans hj))
  · unfold realSpectrum
    rw [label_entry,degree_entry hN hm true i,hui,hi]
    simp [realKind,FactorKind.center]
  · unfold realSpectrum
    rw [label_entry,degree_entry hN hm true j,huj,hj]
    simp [realKind,FactorKind.center]

end TypeBD
end ClassicalFPP.SectionNine
