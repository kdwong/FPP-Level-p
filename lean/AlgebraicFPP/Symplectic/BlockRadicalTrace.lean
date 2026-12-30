import AlgebraicFPP.Symplectic.BlockRadicalEntries

/-! The trace of the action on the full nilradical, in the order of the split basis. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates

open SectionFour Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

variable (r : d.LowerOrder)
local notation "M" => UnitaryMatrixLie p q
local notation "I" => Fin (p + q)
local notation "b" => fun i ↦ (r.slot i).1
local notation "σ" => r.slot.trans Q.order.symm


local notation "S" => ↥(slots (b))

theorem radicalTrace_slots (X : Q.parabolic) :
    LinearMap.trace ℂ Q.radical (Q.radicalAction X) =
      ∑ a : S, (Q.orderedLie r X.val a.val.1 a.val.1 - Q.orderedLie r X.val a.val.2 a.val.2) := by
  rw [← LinearMap.trace_conj' _ (Q.radicalEquiv r),
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (S)), Matrix.trace]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  let Y := (Q.radicalEquiv r).symm (Pi.basisFun ℂ (S) a)
  change Q.orderedLie r (Q.radicalAction X Y : g) a.val.1 a.val.2 = _
  rw [Q.radical_bracket,(Q.orderedLie r).map_lie,show Q.orderedLie r Y.val = _ from Q.radical_matrix_unit r a,
    Ring.lie_def,Matrix.sub_apply,Matrix.mul_single_apply_same,Matrix.single_mul_apply_same,
    mul_one,one_mul]

private theorem slotDifference {n t : ℕ} (c : Fin n → Fin t) (x : Fin n → ℂ) :
    (∑ a : ↥(slots c), (x a.val.1 - x a.val.2)) =
      ∑ i, ((∑ j, if c j < c i then (1 : ℂ) else 0) -
        (∑ j, if c i < c j then (1 : ℂ) else 0)) * x i := by
  rw [Finset.sum_coe_sort (slots c) (fun a ↦ x a.1 - x a.2)]
  unfold slots
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  have h (i j) : (if c j < c i then x i - x j else 0) =
      (if c j < c i then x i else 0) - (if c j < c i then x j else 0) := by split <;> simp
  simp only [h,Finset.sum_sub_distrib,sub_mul,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm (f := fun i j ↦ if c j < c i then x j else 0)]

private theorem slotCount (T : Fin d.length → Prop) [DecidablePred T] :
    (∑ i, if T ((b) i) then (1 : ℂ) else 0) =
      (↑(∑ j, if T j then ((d.block j).topSize + (d.block j).bottomSize : ℝ) else 0) : ℂ) := by
  rw [r.slot.sum_comp (fun a : d.SplitSlot ↦ if T a.1 then (1 : ℂ) else 0),
    Fintype.sum_sigma,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : T j <;> simp [hj]

theorem radicalTrace (X : Q.parabolic) :
    LinearMap.trace ℂ Q.radical (Q.radicalAction X) =
      ∑ i, (2 * (d.rhoRadical ((b) i) : ℂ)) * Q.orderedLie r X.val i i := by
  rw [Q.radicalTrace_slots r X,
    slotDifference (b) (fun i ↦ Q.orderedLie r X.val i i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [slotCount r (· < (b) i),slotCount r ((b) i < ·)]
  unfold UnitaryBlockDatum.rhoRadical
  rw [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_ofNat]
  ring

end ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates
