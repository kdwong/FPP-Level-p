import ClassicalFPP.SplitSymplecticSignWitness
import Mathlib.Data.Finset.BooleanAlgebra

/-! The complementary exterior monomial in the primal lowest type. -/

open scoped Classical

namespace ClassicalFPP

/-- When every plane has the prescribed extremal degree and every unpaired
line has the prescribed parity, the two primal exterior columns are the
complements of the unique dual columns in reverse order. Here P labels
the isotropic axes in the dual columns, and L₀ labels the trivial lines. -/
theorem sign_primalExterior_monomials_unique
    {I : Type*} [Fintype I] [DecidableEq I]
    (P L L₀ S T : Finset I) (partner : I → I)
    (hcover : ∀ i, i ∈ P ∨ i ∈ P.image partner ∨ i ∈ L)
    (hdis : Disjoint P L) (hL₀ : L₀ ⊆ L) (hdegree : Sᶜ.card = P.card)
    (hplane : ∀ i ∈ P,
      (if partner i ∈ S then (1 : ℤ) else 0) + (if partner i ∈ T then 1 else 0) -
        (if i ∈ S then 1 else 0) - (if i ∈ T then 1 else 0) = 2)
    (hline : ∀ i ∈ L, ((if i ∈ S then (1 : ℕ) else 0) + (if i ∈ T then 1 else 0)) % 2 =
      if i ∈ L₀ then 1 else 0) :
    S = Pᶜ ∧ T = (P ∪ L₀)ᶜ := by
  have hp (i : I) (hi : i ∈ P) :
      (if i ∈ Tᶜ then (1 : ℤ) else 0) + (if i ∈ Sᶜ then 1 else 0) -
        (if partner i ∈ Tᶜ then 1 else 0) - (if partner i ∈ Sᶜ then 1 else 0) = 2 := by
    have h := hplane i hi
    simp only [Finset.mem_compl] at *
    split_ifs at h ⊢ <;> omega
  have hl (i : I) (hi : i ∈ L) :
      ((if i ∈ Tᶜ then (1 : ℕ) else 0) + (if i ∈ Sᶜ then 1 else 0)) % 2 =
        if i ∈ L₀ then 1 else 0 := by
    have h := hline i hi
    simp only [Finset.mem_compl] at *
    split_ifs at h ⊢ <;> omega
  obtain ⟨hT, hS⟩ := splitSymplectic_sign_monomials_unique P L L₀ Tᶜ Sᶜ partner
    hcover hdis hL₀ hdegree hp hl
  exact ⟨by simpa only [compl_compl] using congrArg compl hS,
    by simpa only [compl_compl] using congrArg compl hT⟩

end ClassicalFPP
