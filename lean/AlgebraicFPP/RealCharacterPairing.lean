import SharedGK.Modules.Basic
import AlgebraicFPP.RealInducedSymmetry

noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine
open Rows

variable {N : ℕ} {μ : Fin N → ℕ} {u : Fin (N - column μ 2) → ℝ}

/-- Positions of the one-dimensional characters of a given parity.
Distinct copies of an exponent have distinct positions. -/
abbrev RealPositions (μ : Fin N → ℕ) (b : ℕ) :=
  {i // realDegrees μ i = b}

private theorem multiplicity_of_exponent (b : ℕ) (x : ℝ) :
    Fintype.card {i : RealPositions μ b // u i.val = x} =
      (residualExponents μ u b).count x := by
  classical
  let e : {i : RealPositions μ b // u i.val = x} ≃
      {i // realDegrees μ i = b ∧ x = u i} :=
    ⟨fun i ↦ ⟨i.val.val,i.val.property,i.property.symm⟩,
     fun i ↦ ⟨⟨i.val,i.property.1⟩,i.property.2.symm⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩
  rw [Fintype.card_congr e,Fintype.card_subtype,residualExponents,Multiset.count_map]
  simp only [Finset.card,Finset.filter_val,Multiset.filter_filter,and_comm]

/-- Equal residual multisets give an exponent-preserving pairing
of opposite parities, including at repeated and zero parameters. -/
theorem pair_real_characters (h : residualExponents μ u 0 = residualExponents μ u 1) :
    ∃ e : RealPositions μ 0 ≃ RealPositions μ 1, ∀ i, u (e i).val = u i.val := by
  classical
  let v (b : ℕ) (i : RealPositions μ b) := u i.val
  let q (x : ℝ) : {i // v 0 i = x} ≃ {i // v 1 i = x} := Fintype.equivOfCardEq
    ((multiplicity_of_exponent (μ := μ) (u := u) 0 x).trans
      ((congrArg (fun s ↦ Multiset.count x s) h).trans
        (multiplicity_of_exponent (μ := μ) (u := u) 1 x).symm))
  let e := (Equiv.sigmaFiberEquiv (v 0)).symm.trans
    ((Equiv.sigmaCongrRight q).trans (Equiv.sigmaFiberEquiv (v 1)))
  exact ⟨e,fun i ↦ (q (v 0 i) ⟨i,rfl⟩).property⟩

end ClassicalFPP.SectionNine
