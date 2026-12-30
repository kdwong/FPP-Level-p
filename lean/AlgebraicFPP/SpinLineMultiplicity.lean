import AlgebraicFPP.CliffordMultiplicity
import AlgebraicFPP.CliffordFullSign

/-! Simultaneous signs on the specified spinor summands of the two rows. -/

noncomputable section
open scoped Classical TensorProduct
open Module
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

variable {c d : ℕ} {X Y W : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]

open SpinClifford
namespace Axes

private local instance (n : ℕ) : Module.Finite ℂ (standardSpace (Fin n)) :=
  Module.Finite.of_basis (Pi.basisFun ℂ (Fin (Fintype.card (Fin n) / 2))).ExteriorAlgebra

theorem odd_first_signs {n : ℕ} (ho : n % 2 = 1)
    (F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ (standardSpace (Fin n)))
    (ε : ℂ) (e : Fin c ↪ Fin n)
    {D : Axes c Y} {V : Submodule ℂ Y} [FiniteDimensional ℂ V]
    (k : D.Preserves V) (hc : 0 < c) (hd : d ≤ 1) (hp : d ≠ 0 ∨ c % 2 = 1)
    (hn : spinDimension n * finrank ℂ V = spinDimension (c+d) * spinDimension c) :
    AxisSpin (c := c) (W := spinRow F ε ⊗[ℂ] V) d ((preserves_spinRow F e ε).diagonalAction k) := by
  have h₁ : Odd (Fintype.card (Fin n)) := by simpa only [Fintype.card_fin, Nat.odd_iff] using ho
  have h₂ : finrank ℂ (standardSpace (Fin n)) = spinDimension n := by
    simpa only [Fintype.card_fin] using odd_spin_dimension h₁
  have hs : spinRow F ε = ⊤ := by simp [spinRow, Nat.even_iff, ho]
  suffices aux : ∀ (U : Submodule ℂ (standardSpace (Fin n))), U = ⊤ →
      ∀ h : (ofClifford F e).Preserves U, AxisSpin (c := c) (W := U ⊗[ℂ] V) d (h.diagonalAction k) from
    aux _ hs (preserves_spinRow F e ε)
  intro U hU h
  subst U
  exact k.odd_axis h hc hd hp (by rwa [h₂])

/-- For two rows of the same size, the prescribed half-spin spaces
are used independently. -/
theorem split_spin_signs (hc : 0 < c)
    (F G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ (standardSpace (Fin c)))
    (ε δ : ℂ) (hε : ε * ε = 1) (hδ : δ * δ = 1) :
    AxisSpin (c := c) (W := spinRow F ε ⊗[ℂ] spinRow G δ) 0
      ((preserves_spinRow F (Function.Embedding.refl _) ε).diagonalAction
      (preserves_spinRow G (Function.Embedding.refl _) δ)) := by
  have hf := spinRow_dimension hc F ε hε
  have hg := spinRow_dimension hc G δ hδ
  by_cases he : Even (Fintype.card (Fin c))
  · exact split_half_signs F G ε δ hc he (by rw [spinRow,if_pos he]) (by rw [spinRow,if_pos he])
      (preserves_spinRow F (Function.Embedding.refl _) ε)
      (preserves_spinRow G (Function.Embedding.refl _) δ) hf hg
  have ho : c % 2 = 1 := by
    rw [Fintype.card_fin,Nat.even_iff] at he
    omega
  exact odd_first_signs (d := 0) ho F ε (Function.Embedding.refl _) (preserves_spinRow G (Function.Embedding.refl _) δ) hc (by decide) (.inr ho) (by rw [hg, Nat.add_zero])

/-- When the dimensions differ by one, put the odd row first. -/
theorem mixed_spin_signs {m n : ℕ} (hc : 0 < c)
    (ho : m % 2 = 1) (hs : m = c + 1 ∧ n = c ∨ m = c ∧ n = c + 1)
    (F : CliffordAlgebra (form (Fin m)) →ₐ[ℂ] End ℂ (standardSpace (Fin m)))
    (G : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ (standardSpace (Fin n)))
    (e : Fin c ↪ Fin m) (f : Fin c ↪ Fin n)
    (ε δ : ℂ) (hε : ε * ε = 1) (hδ : δ * δ = 1) :
    AxisSpin (c := c) (W := spinRow F ε ⊗[ℂ] spinRow G δ) 1
      ((preserves_spinRow F e ε).diagonalAction (preserves_spinRow G f δ)) := by
  have hg := spinRow_dimension (show 0 < n by omega) G δ hδ
  refine odd_first_signs (d := 1) ho F ε e (preserves_spinRow G f δ) hc (by decide) (.inl one_ne_zero) ?_
  rw [hg]
  rcases hs with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [h₁,h₂]
  rw [h₁,h₂, mul_comm]

end Axes
end ClassicalFPP.SectionSeven
