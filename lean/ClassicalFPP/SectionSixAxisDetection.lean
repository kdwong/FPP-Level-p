import ClassicalFPP.SectionSixAxisFibre
import ClassicalFPP.SectionSixAxisOperation

/-! Nonvanishing on the prescribed exterior fibre for either Hodge extension. -/

noncomputable section
open Module ClassicalFPP.LieCochain
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix.IntegralDatum
variable {R : IntegralDatum} {I : Finset (Fin R.f)} {z : ℂ}

def Operation.degree (n : ℕ) : Operation → ℕ
  | .contract => n - 1
  | .insert => n + 1

def Operation.act (R : IntegralDatum) (i : Fin R.f) :
    (op : Operation) → R.AxisWedge →ₗ[ℂ] ⋀[ℂ]^(op.degree R.odd.card) (Fin R.f → ℂ)
  | .contract => removeAxis (Pi.basisFun ℂ _) i R.odd.card
  | .insert => exteriorInsertion (Pi.basisFun ℂ _ i) R.odd.card

theorem Operation.contract_ne (i : Fin R.f) (S : Set.powersetCard (Fin R.f) R.odd.card) :
    Operation.contract.act R i (axisExteriorBasis R.odd.card S) ≠ 0 ↔ i ∈ S.val :=
  remove_basis_ne_zero_iff (Pi.basisFun ℂ _) i S

theorem Operation.insert_eq (i : Fin R.f) (S : Set.powersetCard (Fin R.f) R.odd.card) :
    Operation.insert.act R i (axisExteriorBasis R.odd.card S) = 0 ↔ i ∈ S.val :=
  insert_basis_eq_zero_iff (Pi.basisFun ℂ _) i S

namespace Column
variable (T : R.Column I)

theorem act_basis :
    T.op.act R T.i (axisExteriorBasis R.odd.card T.subset) ≠ 0 := by
  have hu := T.uses
  cases hop : T.op with
  | contract =>
    rw [hop] at hu
    exact (Operation.contract_ne T.i T.subset).mpr hu
  | insert =>
    exact (Operation.insert_eq T.i T.subset).not.mpr (T.insertion hop).1

theorem act_complement (hm : R.Mid) :
    T.op.act R T.i (axisExteriorBasis R.odd.card (complementaryColumn T.subset hm)) = 0 := by
  have hu := T.uses
  cases hop : T.op with
  | contract =>
    rw [hop] at hu
    by_contra hn
    have hi := (Operation.contract_ne T.i (complementaryColumn T.subset hm)).mp hn
    exact (Finset.mem_compl.mp hi) hu
  | insert =>
    exact (Operation.insert_eq T.i _).mpr (Finset.mem_compl.mpr (T.insertion hop).1)

theorem act_axisVector (z : ℂ) : T.op.act R T.i (T.axisVector z) ≠ 0 := by
  unfold axisVector
  split
  next hm =>
    exact (exterior_operation_on_complementary_sum (T.op.act R T.i) _ _
      T.act_basis (T.act_complement hm) _).2
  exact T.act_basis

/-- The conclusion holds for every nonzero vector in the signed fibre,
independently of the normalization of the inducing coefficient. -/
theorem act_ne_zero (hz : R.HodgeSign z) {u : R.AxisWedge}
    (hu : u ∈ R.axisFibre z) (hne : u ≠ 0) : T.op.act R T.i u ≠ 0 := by
  rw [T.fibre_eq_span hz] at hu
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu
  have hc' : c ≠ 0 := fun h ↦ hne (hc.symm.trans (by rw [h, zero_smul]))
  rw [← hc, map_smul]
  exact smul_ne_zero hc' (T.act_axisVector z)

/-- Adjoint evaluation after applying the first-column operation. -/
def projected (b : Fin R.f → ℂ) (u : R.AxisWedge) :
    (Fin R.f → ℂ) ⊗[ℂ] (⋀[ℂ]^(T.op.degree R.odd.card) (Fin R.f → ℂ)) :=
  ∑ j, b j • (Pi.basisFun ℂ _ j ⊗ₜ[ℂ] T.op.act R j u)

theorem projected_ne_zero (hz : R.HodgeSign z) (b : Fin R.f → ℂ)
    (hb : ∀ i ∈ I, b i ≠ 0) {u : R.AxisWedge} (hu : u ∈ R.axisFibre z) (hne : u ≠ 0) :
    T.projected b u ≠ 0 :=
  independent_axes_sum_ne_zero (Pi.basisFun ℂ _) b (fun j ↦ T.op.act R j u)
    T.i (hb T.i T.moving) (T.act_ne_zero hz hu hne)

end Column
end ClassicalFPP.SectionSix.IntegralDatum
