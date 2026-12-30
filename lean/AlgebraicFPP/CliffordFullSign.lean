import AlgebraicFPP.CliffordRowSigns

/-! Dimension and the volume character on a specified row, with the
eigenspace selected by the parity of the row dimension. -/

noncomputable section
open scoped Classical TensorProduct
open Module
set_option autoImplicit false
set_option maxHeartbeats 540000

namespace ClassicalFPP.SectionSeven

variable {c d : ℕ} {X Y W : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]

open SpinClifford
namespace Axes

private local instance (n : ℕ) : Module.Finite ℂ (standardSpace (Fin n)) :=
  Module.Finite.of_basis (Pi.basisFun ℂ (Fin (Fintype.card (Fin n) / 2))).ExteriorAlgebra

theorem spinRow_dimension {n : ℕ} (hn : 0 < n)
    (F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ (standardSpace (Fin n)))
    (ε : ℂ) (hε : ε * ε = 1) : finrank ℂ (spinRow F ε) = spinDimension n := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let d : Submodule ℂ (standardSpace (Fin n)) → ℕ := fun U ↦ finrank ℂ U
  by_cases he : Even (Fintype.card (Fin n))
  · have eq : spinRow F ε = chirality F ε := if_pos he
    refine (congrArg d eq).trans ?_
    simpa only [Fintype.card_fin] using half_spin_dimension he F ε hε
  · have eq : spinRow F ε = ⊤ := if_neg he
    refine (congrArg d eq).trans ?_
    dsimp only [d]
    rw [finrank_top]
    simpa only [Fintype.card_fin] using odd_spin_dimension (Nat.not_even_iff_odd.mp he)


theorem split_half_signs [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    (F : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ X)
    (G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ Y)
    (ε δ : ℂ) (hc : 0 < c) (he : Even (Fintype.card (Fin c)))
    {U : Submodule ℂ X} {V : Submodule ℂ Y}
    (hU : U = chirality F ε) (hV : V = chirality G δ)
    (h : (ofClifford F (Function.Embedding.refl _)).Preserves U)
    (k : (ofClifford G (Function.Embedding.refl _)).Preserves V)
    (hu : finrank ℂ U = spinDimension c) (hv : finrank ℂ V = spinDimension c) :
    AxisSpin 0 (h.diagonalAction k) := by
  subst U V
  exact SplitEven.axis_spin F G he ε δ hc hu hv

end Axes
end ClassicalFPP.SectionSeven
